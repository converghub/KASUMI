"""Reference-free work peak search on affine storage paths.

The trial routine receives the graph, the saved state, the parameter and an
iteration budget. Only the outer checks use the analytic peak locations.
All quantities that enter a decision are Fractions.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm, prod

from cascade_pressure_work import OUT, Quadratic, ceil_text, require, write


def dot(a, b):
    require(len(a) == len(b))
    return sum((x*y for x, y in zip(a, b)), Q(0))


def axpy(x, r, y):
    require(len(x) == len(y))
    return [v+r*w for v, w in zip(x, y)]


@dataclass(frozen=True)
class Cut:
    b: Q
    height: Q
    slope: Q
    loss: Q
    it: int

    def value(self, t):
        return self.height+(t-self.b)*self.slope

    def low(self):
        return self.height-self.loss


def support(cuts):
    # Best upper certificate for a finite family of affine majorants.
    # A single line or two lines with opposing slopes suffice.
    best = min((max(x.value(0), x.value(1)), i, i) for i, x in enumerate(cuts))
    for i, x in enumerate(cuts):
        if x.slope > 0:
            for j, y in enumerate(cuts):
                if y.slope < 0:
                    peak = ((x.slope*y.value(0)-y.slope*x.value(0)) /
                            (x.slope-y.slope))
                    best = min(best, (peak, i, j))
    cap, i, j = best
    if i == j:
        require(max(cuts[i].value(0), cuts[i].value(1)) == cap)
        # Try the endpoint of the winning affine majorant.
        t = Q(int(cuts[i].slope >= 0))
    else:
        x, y = cuts[i], cuts[j]
        t = (y.value(0)-x.value(0))/(x.slope-y.slope)
        require(x.value(t) == y.value(t) == cap)
    # Ties at degenerate slopes may need a different maximizing parameter.
    if not 0 <= t <= 1 or min(c.value(t) for c in cuts) != cap:
        left, right = Q(0), Q(1)
        for c in cuts:
            if c.slope > 0:
                left = max(left, (cap-c.value(0))/c.slope)
            if c.slope < 0:
                right = min(right, (cap-c.value(0))/c.slope)
        require(left <= right and min(c.value(left) for c in cuts) == cap, "dual gap")
    return best


def sweep(oracle, n):
    # State is identical to PressureWorkCuts and PressureWorkWorst.
    # The optional second cap retains only the two winning support lines.
    left, right, slack = Q(0), Q(1), Q(0)
    cuts = [oracle(Q(0))]
    incumbent = cuts[0]
    for i in range(n+1):
        b = (left+right)/2
        c = oracle(b)
        cuts.append(c)
        require(c.b == b and c.loss >= 0 and right-left == Q(1, 2**i))
        upper = max(incumbent.low()+slack, c.height+abs(c.slope)/2**(i+1))
        if incumbent.low() < c.low():
            incumbent = c
        lower = incumbent.low()
        require(0 <= upper-lower <= max(slack, c.loss+abs(c.slope)/2**(i+1)))
        slack = max(slack, c.loss)
        if c.slope >= 0:
            left = b
        else:
            right = b
    best, i, j = support(cuts)
    require(lower <= best <= upper, "bounds from supporting lines")
    return cuts, incumbent, upper, best, i, j


class Graph:
    def __init__(self, shape, rho, s0, s1):
        self.n = prod(shape)
        self.rho, self.s0, self.s1 = rho, s0, s1
        require(len(rho) == len(s0) == len(s1) == self.n and
                min(rho) > 0 and min(s0+s1) >= 0)
        loc = list(product(*(range(x) for x in shape)))
        ids = {key: i for i, key in enumerate(loc)}
        self.edges = []
        self.parent = {}
        for i, key in enumerate(loc):
            for k, val in enumerate(key):
                if k == 0 and val+1 == shape[k]:
                    continue
                to = list(key)
                to[k] = (val+1) % shape[k]
                j = ids[tuple(to)]
                if i < j:
                    self.parent[j] = len(self.edges)
                self.edges.append((i, j))
        require(len(self.parent) == self.n-1)
        self.r = [(rho[i]+rho[j])/2 for i, j in self.edges]
        self.m = len(self.r)

    def flow(self, v):
        return [(v[j]-v[i])/r for (i, j), r in zip(self.edges, self.r)]

    def div(self, a):
        r = [Q(0)]*self.n
        require(len(a) == self.m)
        for v, (i, j) in zip(a, self.edges):
            r[i] -= v
            r[j] += v
        return r

    def tree(self, r):
        residual = r.copy()
        a = [Q(0)]*self.m
        for j in reversed(range(1, self.n)):
            e = self.parent[j]
            i = self.edges[e][0]
            a[e] = residual[j]
            residual[i] += residual[j]
        require(not residual[0] and self.div(a) == r, "unbalanced load")
        return a

    def face_sq(self, x):
        return sum(w*z*z for w, z in zip(self.r, x))

    def storage(self, t):
        return [(1-t)*a+t*b for a, b in zip(self.s0, self.s1)]

    def apply(self, s, p):
        b = self.div(self.flow(p))
        return [v+w*x for v, w, x in zip(b, s, p)]

    def cg(self, s, p, load, limit, sizes=None):
        # Clear denominators once for A and the initial residual. CG is
        # unchanged, and each whole vector shares one positive denominator.
        residual = axpy(load, -1, self.apply(s, p))
        mass = lcm(*(v.denominator for v in s), *(v.numerator for v in self.r))
        diag = [int(a*mass) for a in s]
        w = [int(mass/r) for r in self.r]

        def action(v):
            y = [a*x for a, x in zip(diag, v)]
            for (i, j), c in zip(self.edges, w):
                jump = c*(v[j]-v[i])
                y[i] -= jump
                y[j] += jump
            return y

        def reduced(x, den):
            g = gcd(den, *x)
            return [v//g for v in x], den//g

        def scalar(x, y):
            return sum(a*b for a, b in zip(x, y))

        # Let r=R/s, and D be any positive integer rescaling of the
        # search direction d. Its scale is recovered from r.d=r.r.
        # Then alpha*d = (R.D)/(s * D.A.D) D. Restore the next direction
        # by clearing the denominators of r_new + beta*d as a whole.
        base = lcm(*(v.denominator for v in residual))
        start = [int(v*base) for v in residual]
        r, den = start.copy(), 1
        d = r.copy()
        x = [0]*self.n
        n = 0
        while any(r) and n < limit:
            ad = action(d)
            curvature, rd = scalar(d, ad), scalar(r, d)
            require(curvature > 0 and rd > 0, "CG zero curvature")
            x, newden = reduced([curvature*a+rd*b for a, b in zip(x, d)], den*curvature)
            z = [newden*b-y for b, y in zip(start, action(x))]
            require(scalar(z, d) == 0, "CG Galerkin condition")
            if any(z):
                a, b = newden*rd, den*scalar(z, z)
                d = [a*v+b*w for v, w in zip(z, d)]
                factor = gcd(*d)
                d = [v//factor for v in d]
            r, den = z, newden
            if sizes is not None:
                sizes.append(max(value.bit_length() for value in x+r+d+[den]))
            n += 1
        result = axpy(p, Q(mass, base*den), x)
        require([Q(v, base*den) for v in r] == axpy(load, -1, self.apply(s, result)))
        if limit >= self.n:
            require(not any(r), "finite CG failed")
        return result, n

    def certified(self, s, r):
        # Lift, exchange on faces with two active ends, and blend the two.
        if not any(r):
            return Q(0)
        total, mass = sum(r), sum(s)
        dc = total/mass if mass else Q(0)
        h = self.tree(axpy(r, -dc, s))
        route = [v if s[i] and s[j] else Q(0) for (i, j), v in zip(self.edges, h)]
        delta = self.div(route)
        t = [v/w if w else Q(0) for v, w in zip(delta, s)]
        require([x*w for x, w in zip(t, s)] == delta)
        u = self.face_sq(h)+mass*dc*dc
        v = self.face_sq(axpy(h, -1, route))+sum(w*(dc+x)**2 for w, x in zip(s, t))
        c = self.face_sq(route)+sum(w*x*x for w, x in zip(s, t))
        q = Quadratic(u, v, c)
        b = q.argmin()
        face = axpy(h, -b, route)
        cell = [dc+b*x for x in t]
        require(axpy(self.div(face), 1, [w*x for w, x in zip(s, cell)]) == r)
        require(q(b) == self.face_sq(face)+sum(w*x*x for w, x in zip(s, cell)))
        require(0 <= q(b) <= min(u, v))
        return q(b)

    def oracle(self, u, p, f, limit, bits=None):
        load = self.div(u)
        baseline = (self.face_sq(u)-self.face_sq(f))/2
        d = axpy(axpy(f, -1, u), 1, self.flow(p))
        offset = self.face_sq(d)/2-sum(w*v*x for w, v, x in zip(self.r, f, d))

        def trial(b):
            s = self.storage(b)
            z, count = self.cg(s, p, load, limit)
            if bits is not None:
                z = [Q(int(x*(1 << bits)), 1 << bits) for x in z]
            az = self.apply(s, z)
            residual = axpy(load, -1, az)
            cost = self.certified(s, residual)
            stored = baseline-sum(w*x*x for w, x in zip(s, p))/2
            rate = sum((v-w)*(x*x-y*y) for v, w, x, y in
                       zip(self.s1, self.s0, z, p))/2
            height = stored-dot(z, load)+dot(z, az)/2
            diff = axpy(z, -1, p)
            variation = 2*dot(diff, axpy(load, -1, self.apply(s, p)))-dot(diff, self.apply(s, diff))
            require(height == offset-variation/2, "signed trial height")
            return Cut(b, height, rate, cost/2, count)
        return trial


def verify(label, n, oracle, peak, location, exact=False):
    cuts, chosen, upper, best, i, j = sweep(oracle, n)
    require(chosen.low() <= peak <= best and best <= upper, label, "missed maximum")
    require(all(c.value(location) >= peak for c in cuts), "invalid supporting line")
    if exact:
        require(all(c.loss == 0 for c in cuts))
        steep = max(abs(cuts[0].slope), abs(oracle(Q(1)).slope))
        require(upper-chosen.low() <= steep/2**(n+1))
    result = ("positive" if chosen.low() > 0 else "negative" if best < 0 else "unresolved")
    require((result != "positive" or peak > 0) and (result != "negative" or peak < 0))
    return dict(case=label, n=n, samples=len(cuts), cg_total=sum(c.it for c in cuts),
                cg_max=max(c.it for c in cuts), exact_trials=int(all(c.loss == 0 for c in cuts)),
                max_loss=ceil_text(max(c.loss for c in cuts)),
                arg_lower=str(chosen.b), known_arg=str(location), support_i=str(cuts[i].b),
                support_j=str(cuts[j].b), lower=ceil_text(chosen.low(), down=True),
                maximum=ceil_text(peak), upper=ceil_text(best), bracket=ceil_text(upper),
                width=ceil_text(best-chosen.low()), original_width=ceil_text(upper-chosen.low()),
                sign=result)


def two_cells():
    graph = Graph((2,), [Q(1)]*2, [Q(0)]*2, [Q(2)]*2)
    n = 24
    cases = []
    for a, f in product((Q(0), Q(1, 3), Q(1, 2), Q(2, 3), Q(3, 4), Q(1), Q(4, 3)),
                        (Q(0), Q(1, 2), Q(1), Q(2))):
        target = max(Q(0), min(Q(1), 1/a-1)) if a else Q(1)

        def truth(t):
            return (4-f*f)/2-2*t*a*a-Q(2)/(1+t)

        peak = truth(target)
        if a == Q(2, 3) and f == Q(1, 2):
            require((truth(0), peak, truth(1)) == (Q(-1, 8), Q(7, 72), Q(-1, 72)))
        for bits in (None, 4, 12):
            pilot = graph.oracle([Q(2)], [-a, a], [f], 2, bits)

            def checked(t):
                cut = pilot(t)
                require(cut.low() <= truth(t) <= cut.height)
                return cut

            row = verify("two", n, checked, peak, target, exact=bits is None)
            row.update(amplitude=str(a), face=str(f), bits="exact" if bits is None else bits,
                       left_value=str(truth(Q(0))), right_value=str(truth(Q(1))))
            cases.append(row)
    return cases


def setup(kind):
    shape = (3, 4, 4) if kind == "plain" else (3, 3, 3)
    cells = list(product(*(range(n) for n in shape)))
    count = len(cells)
    if kind == "plain":
        where = Q(2, 5)
        rho = [Q(1)]*count
        a = [Q(0)]*count
        b = [Q(8)]*count
        raw = [Q((i-1)*3+(1, -2, 1)[i]+(-1)**j*2+(i-1)*(-1)**k+(-1)**(j+k), 8)
               for i, j, k in cells]
    elif kind in {"mixed", "tiny", "swap"}:
        where = Q(7, 13)
        rho = [Q((1, 40, 1000)[(i+2*j+k) % 3]) for i, j, k in cells]
        a = [Q((1+i)*(j == 0), 4) if kind == "swap" else Q(0) for i, j, k in cells]
        b = [Q((2+k)*(j == 1), 4) for i, j, k in cells]
        if kind == "tiny":
            b = [x/2**20 for x in b]
        raw = [Q(7*i-4*j+3*k+i*j+2*k*j, 8) for i, j, k in cells]
    else:
        raise ValueError(kind)
    graph = Graph(shape, rho, a, b)
    sm = graph.storage(where)
    shift = dot(sm, raw)/sum(sm)
    p = [x-shift for x in raw]
    target = graph.tree([s*x for s, x in zip(sm, p)])
    # Oriented elementary circulation. Nonzero work with the through-flow
    # makes arbitrarily small, signed changes visible.
    index = {edge: k for k, edge in enumerate(graph.edges)}
    cycle = [Q(0)]*graph.m
    jump = shape[-1]
    for i, j, value in ((0, 1, 1), (1, jump+1, 1), (0, jump, -1), (jump, jump+1, -1)):
        cycle[index[i, j]] = Q(value)
    require(not any(graph.div(cycle)))
    if dot([w*x for w, x in zip(graph.r, target)], cycle) < 0:
        cycle = [-x for x in cycle]
    target = axpy(target, 1, cycle)
    u = axpy(target, 1, graph.flow(p))
    require(graph.apply(sm, p) == graph.div(u))
    # Fixed p solves the manufactured system exactly at the interior point.
    # The offset is therefore a global upper bound attained there. At both
    # endpoints an independent residual test provides a positive gap floor.
    endpoint = []
    for s in (a, b):
        r = axpy(graph.div(u), -1, graph.apply(s, p))
        endpoint.append(dot(r, r)**2/(2*dot(r, graph.apply(s, r))))
    weight = min(endpoint)/(8*(1+graph.face_sq(cycle)+graph.face_sq(target)))
    return graph, p, u, target, cycle, weight, where, min(endpoint)


def grids(off_path=False):
    rows = []
    for kind in ("plain", "mixed", "tiny", "swap"):
        g, p, u, target, v, eps, where, edge = setup(kind)
        if off_path:
            # Cellwise sign changes preserve the complete work function and
            # its maximizing parameter because the storage is diagonal.
            new = [-x if i % 5 == 0 else x for i, x in enumerate(p)]
            require([x*x for x in p] == [x*x for x in new] and new != p)
            left = axpy(g.div(u), -1, g.apply(g.s0, new))
            right = axpy(g.div(u), -1, g.apply(g.s1, new))
            require(any(a*b > 0 for a, b in zip(left, right)), "off-path control")
            p = new
        # Perturbing the recorded face changes only the constant offset.
        # Reuse the same pilot computations for the three signs.
        for limit in (1, 4, g.n):
            cost = g.oracle(u, p, target, limit)
            lookup = {}

            def base(b):
                if b not in lookup:
                    lookup[b] = cost(b)
                return lookup[b]

            for direction in (-1, 0, 1):
                f = axpy(target, direction*eps, v)
                peak = (g.face_sq(target)-g.face_sq(f))/2
                require(peak < edge and (peak == 0 if not direction else peak*direction < 0))

                def pilot(b):
                    c = base(b)
                    return Cut(b, c.height+peak, c.slope, c.loss, c.it)

                row = verify(kind, 28, pilot, peak, where, exact=limit == g.n)
                row.update(cells=g.n, cap=limit, change=direction,
                           endpoint_upper=ceil_text(peak-edge), rho_max=str(max(g.rho)))
                rows.append(row)
            print(kind, "CG limit", limit, "max reached", row["cg_max"],
                  "samples", len(lookup), flush=True)
    return rows


def main():
    OUT.mkdir(exist_ok=True, parents=True)
    two = two_cells()
    write("two", two)
    print(len(two), "two-cell checks", flush=True)
    many = grids()
    write("sweep", many)
    control = grids(True)
    require(all((a["maximum"], a["known_arg"]) == (b["maximum"], b["known_arg"])
                for a, b in zip(many, control)))
    write("sweep_control", control)
    print(len(many)+len(control), "three-dimensional parameter sweeps")


if __name__ == "__main__":
    main()
