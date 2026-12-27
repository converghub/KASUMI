"""Tile fields and quadrature for the separate moving-domain balance check."""
import math
from collections import defaultdict
from dataclasses import dataclass
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from functools import lru_cache


getcontext().prec = 108
ZERO, ONE, HALF = D(0), D(1), D("0.5")
I = range(3)
J, S = (1, 2, 1), (1, 0, -1)
L = (ZERO, D("0.25"), ONE)
CHECKS = defaultdict(int)
ERRORS = defaultdict(lambda: ZERO)
FLOORS = {}
TOL = D("1e-44")


def dec(x):
    return D(x.numerator) / x.denominator if isinstance(x, Q) else D(x)


def require(name, condition):
    CHECKS[name] += 1
    if not condition:
        raise ArithmeticError(name)


def agree(name, x, y):
    x, y = dec(x), dec(y)
    err = abs(x - y) / max(ONE, abs(x), abs(y))
    ERRORS[name] = max(ERRORS[name], err)
    CHECKS[name] += 1
    if err > TOL:
        raise ArithmeticError(f"{name}: {x} vs {y}, error {err}")


def strict(name, x):
    require(name, x > 0)
    FLOORS[name] = min(FLOORS.get(name, x), x)


def compare(name, x, y):
    require(name + "_length", len(x) == len(y))
    for a, b in zip(x, y):
        agree(name, a, b)


def legendre(n, x):
    a, b = ONE, x
    for k in range(2, n + 1):
        a, b = b, ((2*k - 1)*x*b - (k-1)*a)/k
    return b, n*(a - x*b)/(1 - x*x)


@lru_cache(None)
def rule(n):
    nodes = []
    for j in range(1, n + 1):
        x = D.from_float(math.cos(math.pi*(j - .25)/(n + .5)))
        for _ in range(12):
            value, grad = legendre(n, x)
            x -= value/grad
        value, grad = legendre(n, x)
        agree("Legendre root", value, 0)
        nodes.append((x, 2/((1 - x*x)*grad**2)))
    for k in range(2*n):
        agree("quadrature moment", sum(w*(x**k if k else ONE) for x, w in nodes),
              D(2)/(1 + k) if k % 2 == 0 else ZERO)
    return nodes


def quadrature(lo, hi, n):
    for x, w in rule(n):
        yield ((1 - x)*lo + (1 + x)*hi)/2, w*(hi - lo)/2


def psi(x):
    return x*x.ln() - x


def speed(p):
    return (p + 3)/(2*(p - 1))


def rate(p):
    return (p - 1)**2/(p + 3)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


@dataclass(frozen=True)
class State:
    rho: D
    pi: D
    v: tuple
    omega: tuple
    shift: D

    @property
    def temp(self):
        return self.pi/self.rho

    @property
    def pressure(self):
        return self.pi - self.shift

    @property
    def internal(self):
        return self.pi + self.shift

    @property
    def energy(self):
        return self.internal + self.rho*dot(self.v, self.v)/2

    def conserved(self):
        return (self.rho, *(self.rho*x for x in self.v), self.energy)

    def flux(self, axis, grid):
        q = self.conserved()
        v = self.v[axis]
        p = self.pressure
        return tuple((v - grid)*x + w for x, w in zip(
            q, (0, *(p if j == axis else ZERO for j in I), p*v)))


def sources(q):
    pi, theta = q[0].pi, q[0].temp
    slip2 = sum((x - y)**2 for x, y in zip(q[0].v, q[1].v))
    inv = (4*theta - 2)/(4*theta + 3 + (32*theta + 9).sqrt())
    b = max(HALF, pi*max(inv, min(ONE, 3 - 2*pi)))
    k = 2*pi*b*(5 - 2*min(2, max(1, slip2)))/max(HALF/2, slip2)
    result, heat = [], []
    for i in I:
        transfer = sum(q[j].temp - q[i].temp for j in I)
        force, power = [ZERO, ZERO, ZERO], ZERO
        for j in I:
            if abs(i - j) == 1:
                for l in I:
                    dv = q[j].v[l] - q[i].v[l]
                    force[l] += k*dv
                    power += k*dv**2/2
        strict("phasic friction", power)
        heat.append(power)
        result.append((ZERO, *force, transfer + power + dot(force, q[i].v)))
    return b, k, sum(heat), result


class Tile:
    def __init__(self, lo, hi, p, mach, alpha, B, zeta):
        self.lo, self.hi, self.p = lo, hi, p
        self.d, self.delta = speed(p), 1/(32*(1 + speed(lo)))
        self.e, self.m = 4*(1 + hi), 3*(1 + hi)
        self.pre, self.post = 2*(p-1)**2/(3*p + 1), 2*(p-1)**2/(p + 3)
        self.reserve = 10 + 16*(1 + hi*(hi + 3)/(2*(lo - 1)**2))
        self.h, self.jump = 1 - 2*self.delta, p/self.post - 1/self.pre
        self.seed = self.reserve + 4*self.jump*(p-1)*(psi(self.h) - psi(ONE))/self.m
        self.front = 2*self.d*self.delta
        self.meeting = self.front + (self.e/4 - (self.e-self.post)*self.front)/(self.e-self.pre)
        self.boost, self.mach = mach*D(2).sqrt(), mach
        self.alpha, self.B, self.zeta = alpha, B, zeta

    def cuts(self, t):
        cuts = (ZERO, self.front + self.d*t, self.meeting - t, 1 - t, D(2))
        require("strict partition", all(x < y for x, y in zip(cuts, cuts[1:])))
        return cuts

    def states(self, t, x, z, r, k):
        # Direct fields on open charts, continued to their one-sided traces.
        f, xi = 1 + t, r*x
        front = self.front + self.d*t
        u, P, grad = D(-r), ONE, ZERO
        if k == 0:
            R, P, u = self.post, self.p, ZERO
            mu = R*xi
        elif k == 1:
            R = self.pre
            mu = self.post*front + R*(xi-front)
        elif k == 2:
            R = self.e
            mu = self.m - R*(1 - t - xi)
        else:
            R, u, mu = 1/f, (x - 2*r)/f, ZERO
        if k == 3:
            a2 = 1 - 12*t
        else:
            a2 = self.seed - 4*P/R*f.ln()
            if k == 0:
                mark = self.h + mu/(self.p-1)
                a2 += 4*self.jump*mark.ln()
                grad = 4*self.jump*R/((self.p-1)*mark)
        amp, axial = a2.sqrt(), -self.alpha*R/f if k != 3 else ZERO
        return tuple(State(J[i]*R/f, J[i]*P/f,
                           (self.boost + u, self.B + S[i]*r*amp, (z+r*self.alpha*mu)/f),
                           (ZERO, axial, S[i]*grad/(2*amp)), L[i]) for i in I)

    def pde(self, t, x, z, r, k):
        # Fourth-order centered derivative of the actual conserved variables
        # and all nonconstant fluxes in translating x and fixed z.
        q = self.states(t, x, z, r, k)
        b, _, _, expected = sources(q)
        agree("autonomous inverse", b, 1/(1+t))
        h = D("1e-18")
        lhs, dvdx = [[ZERO]*5 for _ in I], [[ZERO]*3 for _ in I]
        for direction in range(3):
            for scale, weight in ((-2, 1), (-1, -8), (1, 8), (2, -1)):
                args = [t, x, z]
                args[direction] += scale*h
                qt = self.states(*args, r, k)
                for i, state in enumerate(qt):
                    vector = (state.conserved() if direction == 0 else
                              state.flux(0, self.boost) if direction == 1 else state.flux(2, ZERO))
                    for l, v in enumerate(vector):
                        lhs[i][l] += weight*v
                    if direction == 1:
                        for l in I:
                            dvdx[i][l] += weight*state.v[l]
        for i in I:
            compare("Euler residual", [x/(12*h) for x in lhs[i]], expected[i])
            compare("curl derivative", [-dvdx[i][2]/(12*h), dvdx[i][1]/(12*h)], q[i].omega[1:])

    def traces(self, t, r):
        z, f = self.zeta*(1+t), 1+t
        _, front, join, outside, end = self.cuts(t)
        left = self.states(t, r*front, z, r, 1)
        right = self.states(t, r*front, z, r, 0)
        incoming, outgoing = sources(left), sources(right)
        agree("drag jump", outgoing[2], self.p*incoming[2])
        agree("resistance jump", outgoing[1], self.p*incoming[1])
        shock, reversible = ZERO, ZERO
        for a, b in zip(left, right):
            compare("shock RH", a.flux(0, self.boost+r*self.d), b.flux(0, self.boost+r*self.d))
            j = -r*a.rho*(a.v[0]-self.boost-r*self.d)
            strict("mass flux", j)
            strict("entropy jump", (b.pi/a.pi).ln() - 2*(b.rho/a.rho).ln())
            strict("vorticity square rise", dot(b.omega, b.omega) - dot(a.omega, a.omega))
            agree("normal Mach squared", j*j/(2*a.pi*a.rho), (3*self.p + 1)/4)
            # Isentropic compression to b.rho, followed by heat at fixed density.
            adiabatic = a.temp*(b.rho/a.rho)
            shock += j*(b.temp - adiabatic)
            reversible += j*(adiabatic + b.shift/b.rho - a.internal/a.rho)
        for xx, k1, k2, side, drift in ((join, 1, 2, r, -r), (outside, 2, 3, r, -r),
                                        (ZERO, 0, 0, -r, 0), (end, 3, 3, -r, 0)):
            before = self.states(t, r*xx, z, r, k1)
            after = self.states(t, side*xx, z, side, k2)
            for a, b in zip(before, after):
                compare("contact RH", a.flux(0, self.boost+drift), b.flux(0, self.boost+drift))
        return f*shock, f*reversible

    def heat(self, t):
        integral = [ZERO, ZERO, ZERO]
        for u, dt in quadrature(ZERO, t, 18):
            f = 1+u
            cuts = self.cuts(u)
            for r in (1, -1):
                shock, rev = self.traces(u, r)
                integral[0] += dt*rev
                integral[1] += dt*shock
                for k, (l, h) in enumerate(zip(cuts, cuts[1:])):
                    for xi, dx in quadrature(l, h, 2):
                        q = self.states(u, r*xi, self.zeta*f, r, k)
                        b, _, drag, _ = sources(q)
                        agree("autonomous inverse", b, 1/f)
                        div = (1+int(k == 3))/f
                        integral[0] -= dt*f*dx*div*sum(row.pressure for row in q)
                        integral[2] += dt*f*dx*drag
        W, S0, F = integral
        agree("shock volume", S0, 4*t*rate(self.p))
        agree("drag volume", F, 4*(self.p+7)*t + 8*(1+(self.p+3)*self.delta
                                                -(self.p+1)/2)*(1+t).ln())
        agree("physical budget", W + S0 + F, 4*t*(self.p+3+sum(L)))
        strict("integrated drag above floor", F-32*t)
        return integral

    def section(self, t, degree):
        f, lag = 1 + t, self.delta+t/2
        z = self.zeta*f
        cuts = self.cuts(t)
        moments = [ZERO]*(degree+1)
        column = [[ZERO]*5 for _ in I]
        history = [[ZERO]*7 for _ in I]
        axial = chan_a = chan_c = slip = internal = ZERO
        for r in (1, -1):
            for k, (l, h) in enumerate(zip(cuts, cuts[1:])):
                self.pde(t, r*(l+h)/2, z, r, k)
                for xi, dx in quadrature(l, h, 16):
                    q = self.states(t, r*xi, z, r, k)
                    for i, state in enumerate(q):
                        internal += dx*f*state.internal
                        test = state.rho*(state.v[2]**4 + state.v[0]**3 + state.v[1]**2)
                        for j, value in enumerate((*state.conserved(), state.internal, test)):
                            history[i][j] += dx*f*value
                    for n in range(degree+1):
                        moments[n] += dx*(f*q[0].pi)**n
                    R = -q[1].omega[1]*f/self.alpha
                    d = 2*(q[0].v[1]-q[1].v[1])*(q[0].omega[2]-q[1].omega[2])
                    g = selector(d)
                    agree("selection", g, int(k == 0))
                    for w in (d - ONE/3, d + ONE/3):
                        agree("deadband", selector(w), g)
                    a, c = allocation(R, d)
                    for delta_r, delta_d in ((ONE/100, ONE/3), (-2*R, -d), (-ONE, 2*ONE)):
                        m, n = allocation(R+delta_r, d+delta_d)
                        bound = abs(delta_r) + (self.e*abs(delta_d) if abs(delta_d) > ONE/3 else 0)
                        require("noise Lipschitz", abs(a-m)+abs(c-n) <= bound + TOL)
                    chan_a += dx*a
                    chan_c += dx*c
                    axial -= dx*q[1].omega[1]
                    slip += dx*f*q[0].rho*(q[0].v[1]-q[1].v[1])**2
                    for offset, dw in quadrature(-HALF, HALF, 2):
                        edge = self.states(t, r*xi, z + offset*f, r, k)
                        for i, state in enumerate(edge):
                            for j, value in enumerate(state.conserved()):
                                column[i][j] += f*dx*dw*value
                    top = self.states(t, r*xi, z + f/2, r, k)
                    bottom = self.states(t, r*xi, z - f/2, r, k)
                    for a, b in zip(top, bottom):
                        agree("internal side flux", a.internal*(a.v[2]-self.zeta-HALF),
                               b.internal*(b.v[2]-self.zeta+HALF))
        agree("shear calibration", axial*f/(2*self.m), self.alpha)
        agree("shock channel", chan_a, 4*lag*rate(self.p))
        agree("partner channel", chan_c, 4*lag*(self.p-1-rate(self.p)))
        second = (self.m*self.reserve + 1 - 12*t -
                  4*f.ln()*(1-t + (self.p+3)*lag) + 2*(self.p+1)*(psi(f)-psi(ONE)))
        agree("slip moment", slip, 2*second)
        base = ((2 + 4*lag + self.m/2 + ONE/6 + self.alpha**2*self.m**3/(6*f*f))
                /(self.m+1) + ONE/24)
        for i in I:
            mass, ux, uy, uz, eng = column[i]
            agree("projected mass", mass, 2*J[i]*(self.m+1))
            velocity = (ux/mass, uy/mass, uz/mass)
            compare("projected velocity", velocity, (self.boost, self.B, self.zeta))
            temp = (eng - 4*f*L[i])/mass - dot(velocity, velocity)/2
            agree("projected temperature", temp, base + S[i]**2*second/(2*(self.m+1)))
        for k in range(1, degree+1):
            agree("pressure recurrence", (moments[k]-moments[k-1])/(2*lag),
                  self.p**k+3*self.p**(k-1))
        return (internal, chan_a, chan_c, moments, sum(history, []), sum(column, []))
