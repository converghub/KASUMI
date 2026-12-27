"""Independent coordinate-Fraction checks and a tiny paired exact-CG timing study."""
from fractions import Fraction as Q
import platform
from statistics import median
import sys
from time import perf_counter_ns, process_time_ns

from cascade_pressure_work import OUT, ceil_text, require, write
from cascade_pressure_work_sweep import axpy, dot, setup


def raw_cg(self, s, p, load, limit):
    z = p.copy()
    residual = axpy(load, -1, self.apply(s, z))
    d = residual.copy()
    n = 0
    while any(residual) and n < limit:
        ad = self.apply(s, d)
        denom = dot(d, ad)
        require(denom > 0, "CG zero curvature")
        norm = dot(residual, residual)
        alpha = norm/denom
        z = axpy(z, alpha, d)
        residual = axpy(residual, -alpha, ad)
        d = axpy(residual, dot(residual, residual)/norm, d)
        n += 1
    require(residual == axpy(load, -1, self.apply(s, z)))
    if limit >= self.n:
        require(not any(residual), "finite CG failed")
    return z, n


def comparison():
    cases = []
    for kind in ("plain", "mixed", "tiny", "swap"):
        graph, p, u, _, _, _, _, _ = setup(kind)
        load = graph.div(u)
        for b in (Q(0), Q(1, 2), Q(215587, 2**18), Q(286514587, 2**29)):
            s = graph.storage(b)
            for n in range(6):
                a = graph.cg(s, p, load, n)
                c = raw_cg(graph, s, p, load, n)
                require(a == c, "iterate", kind, b, n)
                cases.append(dict(shape=kind, parameter=str(b), limit=n, steps=a[1], matched=1))
        zeros = [Q(0)]*graph.n
        require(graph.cg(s, zeros, zeros, graph.n) == (zeros, 0), "zero residual")
    return cases


def paired():
    trials = []
    summary = []
    settings = (("plain", Q(1, 2)), ("mixed", Q(0)), ("mixed", Q(1, 2)),
                ("tiny", Q(7, 16)), ("swap", Q(9, 16)))
    for label, (kind, b) in enumerate(settings):
        graph, p, u, _, _, _, _, _ = setup(kind)
        s = graph.storage(b)
        load = graph.div(u)
        sizes = []
        answer = graph.cg(s, p, load, graph.n, sizes)
        require(graph.apply(s, answer[0]) == load)
        elapsed = {"fraction": [], "integer": []}
        cpu = {"fraction": [], "integer": []}
        for run in range(4):
            methods = ("fraction", "integer") if (label+run) % 2 else ("integer", "fraction")
            for order, name in enumerate(methods):
                solve = raw_cg if name == "fraction" else type(graph).cg
                wall0, cpu0 = perf_counter_ns(), process_time_ns()
                result = solve(graph, s, p, load, graph.n)
                used = process_time_ns()-cpu0
                total = perf_counter_ns()-wall0
                require(result == answer, "not the same exact solve", name, kind)
                elapsed[name].append(total)
                cpu[name].append(used)
                trials.append(dict(case=kind, parameter=str(b), repetition=run+1, order=order+1,
                                   method=name, steps=answer[1], wall_ns=total, cpu_ns=used))
            print(kind, str(b), run+1, flush=True)

        def ratios(data):
            return [Q(v, w) for v, w in zip(data["fraction"], data["integer"])]

        summary.append(dict(case=kind, parameter=str(b), cells=graph.n, faces=graph.m,
                            steps=answer[1], max_state_bits=max(sizes, default=0),
                            fractional_ms=ceil_text(Q(median(elapsed["fraction"]))/10**6, 6),
                            integer_ms=ceil_text(Q(median(elapsed["integer"]))/10**6, 6),
                            paired_wall=ceil_text(median(ratios(elapsed)), 6),
                            min_wall=ceil_text(min(ratios(elapsed)), 6),
                            paired_cpu=ceil_text(median(ratios(cpu)), 6)))
    return trials, summary


def main():
    OUT.mkdir(exist_ok=True, parents=True)
    checks = comparison()
    write("cg_checks", checks)
    print(len(checks), "iterates matched plus four zero-residual cases", flush=True)
    trials, summary = paired()
    write("cg_trials", trials)
    write("cg_summary", summary)
    write("cg_host", [dict(interpreter=sys.version.split()[0], machine=platform.machine(),
                           os=platform.system(), release=platform.release())])
    print((OUT/"cg_summary.csv").read_text(), end="")


if __name__ == "__main__":
    main()
