"""Independent exact checks via gauge-fixed elimination and determinant/Sturm tests.

Only uses the Python standard library. The graph solver in Lean uses CG and
two samples per search stage. This verifier does neither.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Tuple


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


@dataclass(frozen=True)
class Problem:
    name: str
    q: Q
    vertices: Tuple[tuple, ...]  # s0, s1, saved p
    faces: Tuple[tuple, ...]     # src, dst, w, predicted u, saved f

    def encode(self):
        return ' '.join(map(str, (self.name, len(self.vertices), len(self.faces), self.q,
                                 *(x for row in self.vertices + self.faces for x in row))))

    def __post_init__(self):
        object.__setattr__(self, "vertices", tuple(tuple(map(Q, row)) for row in self.vertices))
        object.__setattr__(self, "faces", tuple((i, j, Q(w), Q(u), Q(f))
                                               for i, j, w, u, f in self.faces))
        object.__setattr__(self, "q", Q(self.q))
        n = len(self.vertices)
        require(all(s >= 0 and t >= 0 for s, t, _ in self.vertices), 'storage')
        require(all(0 <= i < n and 0 <= j < n and w > 0 for i, j, w, _, _ in self.faces),
                'faces')


def connected(a):
    groups = [{i} for i in range(len(a.vertices))]
    for i, j, *_ in a.faces:
        if groups[i] is not groups[j]:
            both = groups[i] | groups[j]
            for v in both:
                groups[v] = both
    return [sorted(g) for i, g in enumerate(groups) if min(g) == i]


def system(a, t):
    n = len(a.vertices)
    A = [[Q(0) for _ in range(n)] for _ in range(n)]
    b = [Q(0)] * n
    for i, (s0, s1, _) in enumerate(a.vertices):
        A[i][i] = (1-t)*s0 + t*s1
    for i, j, w, u, _ in a.faces:
        A[i][i] += w
        A[j][j] += w
        A[i][j] -= w
        A[j][i] -= w
        b[i] -= u
        b[j] += u
    return A, b


def eliminate(A, b=None):
    """Return determinant or solve an invertible system, with row pivoting."""
    n = len(A)
    rows = [list(map(Q, row)) + ([] if b is None else [Q(b[i])]) for i, row in enumerate(A)]
    det = Q(1)
    for j in range(n):
        k = next((i for i in range(j, n) if rows[i][j]), None)
        if k is None:
            require(b is None, 'singular reduced solve')
            return Q(0)
        if k != j:
            rows[k], rows[j] = rows[j], rows[k]
            det *= -1
        pivot = rows[j][j]
        det *= pivot
        for i in range(j + 1, n):
            if rows[i][j]:
                scale = rows[i][j] / pivot
                for k in range(j, len(rows[i])):
                    rows[i][k] -= scale * rows[j][k]
    if b is None:
        return det
    z = [Q(0)] * n
    for i in reversed(range(n)):
        z[i] = (rows[i][-1] - sum(rows[i][j]*z[j] for j in range(i+1, n))) / rows[i][i]
    return z


def exact_sample(a, t):
    """Work from corrected flux energy; one pointwise gauge per floating component."""
    A, b = system(a, t)
    n = len(A)
    s = [(1-t)*s0+t*s1 for s0, s1, _ in a.vertices]
    floating = [g for g in connected(a) if not any(s[i] for i in g)]
    anchors = {g[0] for g in floating}
    keep = [i for i in range(n) if i not in anchors]
    sol = eliminate([[A[i][j] for j in keep] for i in keep], [b[i] for i in keep])
    z = [Q(0)] * n
    for i, x in zip(keep, sol):
        z[i] = x
    for g in floating:
        # Opposite-endpoint storage-weighted mean. No block or normal solve.
        weight = {i: a.vertices[i][0] + a.vertices[i][1] for i in g}
        total = sum(weight.values())
        if total:
            mean = sum(weight[i]*z[i] for i in g)/total
            for i in g:
                z[i] -= mean
    require(all(sum(A[i][j] * z[j] for j in range(n)) == b[i] for i in range(n)),
            'pressure equation')
    work, slope = Q(0), Q(0)
    for i, j, w, u, f in a.faces:
        corrected = u-w*(z[j]-z[i])
        work += (corrected**2 - f**2)/w
    for i, (s0, s1, p) in enumerate(a.vertices):
        delta = z[i]**2-p**2
        work += s[i]*delta
        slope += (s1-s0)*delta
    return work/2, slope/2


# Small univariate polynomials in ascending coefficient order. [] denotes zero.
def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def at(poly, t):
    y = Q(0)
    for c in reversed(poly):
        y = t*y+c
    return y


def derivative(poly):
    return [i*c for i, c in enumerate(poly) if i]


def divide(p, d):
    require(bool(d), 'division by zero polynomial')
    rem = p.copy()
    q = [Q(0)] * max(0, len(rem)-len(d)+1)
    while len(rem) >= len(d):
        i = len(rem)-len(d)
        q[i] = rem[-1]/d[-1]
        for j, x in enumerate(d):
            rem[i+j] -= q[i]*x
        trim(rem)
    return trim(q), rem


def changes(chain, t):
    signs = [v > 0 for v in (at(p, t) for p in chain) if v]
    return sum(s != r for s, r in zip(signs, signs[1:]))


def count_roots(poly):
    """Open-interval counts without endpoint factors, including odd multiplicity."""
    total, odd = None, 0
    sign = 1
    while len(poly) > 1:
        chain = [poly, derivative(poly)]
        while True:
            _, rem = divide(chain[-2], chain[-1])
            if not rem:
                break
            chain.append([-c / abs(rem[-1]) for c in rem])
        roots = changes(chain, Q(0)) - changes(chain, Q(1))
        if total is None:
            total = roots
        odd += sign * roots
        sign = -sign
        # Last nonzero remainder is proportional to gcd(p,p').
        poly = chain[-1]
    total = total or 0
    require(0 <= odd <= total, 'Sturm counts')
    return total, odd


def bordered(a):
    # For 0<t<1, remove one dof per common null component. The remaining
    # pressure matrix is positive definite, so the bordered determinant has
    # exactly the work-threshold sign. Direct determinant interpolation is
    # independent of CG, interval arithmetic, and both optimizer witnesses.
    anchors = {g[0] for g in connected(a) if not any(a.vertices[i][0] or a.vertices[i][1]
                                                     for i in g)}
    keep = [i for i in range(len(a.vertices)) if i not in anchors]
    degree = len(keep)+1

    def determinant(t):
        A, b = system(a, t)
        c = sum(((u*u - f*f)/w for _, _, w, u, f in a.faces), Q(0)) - 2*a.q
        c -= sum(((1-t)*s0+t*s1)*p*p for s0, s1, p in a.vertices)
        B = [[A[i][j] for j in keep] + [b[i]] for i in keep]
        B.append([b[j] for j in keep] + [c])
        return eliminate(B)

    nodes = list(map(Q, range(degree+1)))
    poly = trim(eliminate([[t**j for j in range(degree+1)] for t in nodes],
                          [determinant(t) for t in nodes]))
    require(at(poly, Q(2, 5)) == determinant(Q(2, 5)), 'interpolation')
    return poly


def independent_sign(a):
    poly = bordered(a)
    ends = [exact_sample(a, Q(i))[0]-a.q for i in range(2)]
    if max(ends) > 0:
        return 'gt'
    if not poly:
        require(not any(ends), 'flat case')
        return 'eq'
    while not poly[0]:
        poly = poly[1:]
    while not at(poly, Q(1)):
        poly, rem = divide(poly, [Q(1), Q(-1)])
        require(not rem, 'endpoint deflation')
    if poly[0] > 0 or at(poly, Q(1)) > 0:
        return 'gt'
    total, odd = count_roots(poly)
    if odd:
        return 'gt'
    return 'eq' if total or max(ends) == 0 else 'lt'


def verify(a, row, expected=None):
    name, tag, depth, left, right, sample, lower, upper, slope = row.split()
    require(name == a.name, 'crossed output rows')
    depth = int(depth)
    left, right, t, lower, upper, slope = map(Q, (left, right, sample, lower, upper, slope))
    require(0 <= left <= t <= right <= 1 and depth >= 0, 'parameter bounds')
    require(right-left == Q(1, 2**depth), 'width')
    require((lower, slope) == exact_sample(a, t), 'value or slope')
    # Concavity and the endpoint signs certify a peak inside the bracket.
    if left > 0:
        require(exact_sample(a, left)[1] >= 0, 'peak left of window')
    if right < 1:
        require(exact_sample(a, right)[1] <= 0, 'peak right of window')
    require(upper == lower + max((left-t)*slope, (right-t)*slope), 'cap')
    require(lower <= upper, 'inverted band')
    answer = 'lt' if upper < a.q else 'gt' if lower > a.q else 'eq' if upper == lower else None
    require(tag == answer, 'tag does not follow from bounds')
    if expected is None:
        expected = independent_sign(a)
    require(tag == expected, 'independent exact sign')
    return tag, depth, t


def verify_packet(a, row, reported):
    """Check 2n+1 rationals by face/cell loops. No pressure or root solve."""
    fields = row.split()
    pre = a.encode().split()
    require(fields[:len(pre)] == pre, 'packet problem')
    tag, param, *tail = fields[len(pre):]
    n = len(a.vertices)
    t = Q(param)
    require(0 <= t <= 1 and len(tail) == 2*n, 'packet dimensions')
    primal = list(map(Q, tail[:n]))
    dual = list(map(Q, tail[n:]))

    def trial(z, u, solved=False):
        value = Q(0)
        balance = [Q(0)]*n
        for i, j, w, pred, saved in a.faces:
            flux = pred - w*(z[j]-z[i])
            balance[i] -= flux
            balance[j] += flux
            value += (flux**2-saved**2)/w
        for i, (s0, s1, pressure) in enumerate(a.vertices):
            storage = (1-u)*s0+u*s1
            if solved:
                require(balance[i] == storage*z[i], 'bad primal pressure')
            value += storage*(z[i]**2-pressure**2)
        return value/2

    lower = trial(primal, t, True)
    upper = max(trial(dual, Q(0)), trial(dual, Q(1)))
    answer = 'lt' if upper < a.q else 'gt' if lower > a.q else 'eq' if lower == upper else None
    require(tag == answer and lower <= upper, 'bad packet relation')
    fields = reported.split()
    require(fields[1] == tag and Q(fields[5]) == t and Q(fields[6]) == lower, 'packet sample')
    require(upper <= Q(fields[7]), 'lost endpoint cap')
    return upper < Q(fields[7])
