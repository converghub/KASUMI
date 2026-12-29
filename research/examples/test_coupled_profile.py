"""Independent algebra, field and sensor checks for the WP 24 examples."""
import json
import math
import subprocess
import unittest
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from pathlib import Path
from random import Random

if __package__:
    from . import coupled_profile as profile
else:
    import coupled_profile as profile

EXAMPLES = Path(__file__).resolve().parent


def case():
    return profile.parse((EXAMPLES / "coupled_profile.json").read_text(encoding="utf-8"))


def heat(m):
    return 2*(m*m-1)**3/(9*m*(m*m+2))


class Profile(unittest.TestCase):
    def test_fixture(self):
        r = profile.experiment(case())
        self.assertEqual(r["evaluations"][0],
                         {"sound": "1", "shock_flux": "1/2", "y": "1/2", "curl_up": "1000000",
                              "curl_down": "500000"})
        self.assertEqual(r["profile"]["uniform_heat_difference_at_most"], "1/20000")
        self.assertEqual(r["probe"]["compatible_u"], ["7/5", "8/5"])
        self.assertEqual(r["probe"]["radius_this_reading"], "1/5")
        self.assertEqual(r["probe"]["estimate"]["fluid"], "5")
        self.assertEqual(r["probe"]["estimate"]["solid"], "3")

    def test_arbitrary_stations(self):
        rng = Random(2731)
        for m in (Q(1000000001, 10**9), Q(2), Q(65, 3), Q(10**7)):
            for omega in (0, -17, 10**20):
                for n in (0, 1, 7):
                    stations = [Q(rng.randint(0, 53), 53) for _ in range(n)]
                    probes = stations + [Q(1, 2), Q(1, 2), Q(29, 47), Q(18, 47)]
                    eps = Q(1, 10**12)
                    result = profile.experiment(dict(case(), normal_mach=m, stations=stations,
                                                query=probes, omega_mid=omega, heat_tolerance=eps))
                    values = result["evaluations"]
                    self.assertTrue(all(Q(x["shock_flux"]) == heat(m) for x in values[:-2]))
                    self.assertEqual(Q(values[n]["curl_up"]), omega)
                    self.assertEqual(Q(values[-1]["sound"])+Q(values[-2]["sound"]), 2)
                    self.assertTrue(all(abs(Q(x["shock_flux"])-heat(m)) < eps for x in values))
                    # A reflected root set makes the signal odd about the center.
                    p = result["profile"]
                    roots = list(map(Q, p["roots"]))
                    self.assertEqual(len(roots), len(set(stations + [1-x for x in stations]
                                                        + [Q(1, 2)])))
                    for y, row in zip(probes, values):
                        b = Q(p["scale"]) * math.prod(y-z for z in roots)
                        db = Q(p["scale"]) * sum(math.prod(y-z for z in roots if z != i)
                                                 for i in roots)
                        a = 1 + Q(p["eta"]) * b/(1+b**2)
                        da = Q(p["eta"]) * db*(1-b*b)/(1+b*b)**2
                        self.assertEqual(Q(row["sound"]), a)
                        self.assertEqual(Q(row["curl_up"]), -m*da)
                        # Mass, normal momentum and total energy on the two branches.
                        rho1, v1, p1 = 1/a**2, m*a, Q(1, 2)
                        ratio = 3*m*m/(m*m+2)
                        rho2, v2, p2 = rho1*ratio, v1/ratio, (4*m*m-1)/6
                        self.assertEqual(rho1*v1, rho2*v2)
                        self.assertEqual(rho1*v1**2+p1, rho2*v2**2+p2)
                        self.assertEqual(v1*(2*p1+rho1*v1*v1/2), v2*(2*p2+rho2*v2*v2/2))

    def test_sensor(self):
        data = case()
        data.pop("probe")
        self.assertEqual(profile.experiment(data)["probe"]["radius_this_reading"], "1")
        for t in (Q(1, 100), Q(1, 3), Q(1)):
            for d in (Q(0), Q(1, 25), Q(1)):
                for u in (Q(1), Q(3, 2), Q(7, 4), Q(2)):
                    y = 1+t*u
                    data["probe"] = {"time": t, "reading": y, "error": d}
                    r = profile.experiment(data)["probe"]
                    a, b = map(Q, r["compatible_u"])
                    self.assertTrue(1 <= a <= u <= b <= 2)
                    self.assertTrue(all(abs(1+t*x-y) <= d for x in (a, b)))
                    self.assertEqual(b-a, Q(r["radius_this_reading"]))
                    self.assertLessEqual(b-a, Q(r["radius_worst_reading"]))
                    if u == Q(3, 2):
                        self.assertEqual(b-a, Q(r["radius_worst_reading"]))
                    for k in ("fluid", "solid"):
                        for w in ("lower_u_heats", "upper_u_heats"):
                            self.assertEqual(abs(Q(r["estimate"][k])-Q(r[w][k])), b-a)

    def test_network(self):
        record = case()["exchange"]
        fixture = profile.experiment(case())["exchange"]
        self.assertEqual(fixture["added_matrix_entry"], "3")
        self.assertEqual(fixture["source_change"]["layer"], "-141/32")
        self.assertEqual(fixture["source_change"]["solid"], "-15/32")
        # Every phase has an active edge. A net source may still vanish.
        zero = profile.network(dict(record, solid_to_cold="1/8"), lambda _: Q(3, 2),
                               Q(2), Q(5, 2))
        self.assertEqual(zero["source_change"]["solid"], "0")
        self.assertEqual(zero["outgoing"]["solid"]["cold"], "1/8")
        for x in (Q(-1), Q(-1, 10**12), Q(1, 8), Q(1)):
            for transfer in (Q(1, 10**6), Q(1), Q(10**15)):
                sides = []
                for z in (Q(0), Q(1, 3), Q(1)):
                    a = dict(record, x1=x, x3=z, solid_to_cold=transfer)
                    out = profile.experiment(dict(case(), exchange=a))["exchange"]
                    t = {k: Q(v) for k, v in out["temperature"].items()}
                    self.assertEqual(t["gas"], Q(1, 2) if x < 0 else Q(5, 4))
                    self.assertEqual(t["layer"], 2-x*x/2-max(x, 0))
                    matrix = out["outgoing"]
                    self.assertTrue(all(any(map(Q, row.values())) for row in matrix.values()))
                    self.assertEqual(Q(matrix["solid"]["cold"]), transfer)
                    gains = {k: Q(v) for k, v in out["source_change"].items()}
                    self.assertEqual(sum(gains.values()), 0)
                    flux = {k: Q(v) for k, v in out["q3_change"].items()}
                    self.assertEqual(sum(flux.values()), 0)
                    for i, temp in t.items():
                        self.assertEqual(gains[i], 2*transfer*(sum(t.values())-6*temp))
                        for j in t:
                            self.assertEqual(Q(matrix[i][j]), -Q(matrix[j][i]))
                    sides.append(flux)
                for i, source in gains.items():
                    self.assertEqual(sides[2][i]-sides[0][i], source)
                    self.assertEqual(3*(sides[1][i]-sides[0][i]), source)
        for field, value in (("x1", 0), ("x1", -2), ("x2", 3), ("x3", -1),
                             ("solid_to_cold", 0), ("time", 1)):
            with self.assertRaises(ValueError):
                profile.experiment(dict(case(), exchange={**record, field: value}))

    def test_network_demo(self):
        src = (EXAMPLES / "coupled.html").read_text(encoding="utf-8")
        src = src.split('<script id="calculation">')[1].split("</script>")[0]
        src += """
const tests=[];
for(let k=0;k<=24;k++) for(let b=0;b<=60;b++) {
  tests.push([k,b,network(k/4,b/100)]);
}
console.log(JSON.stringify(tests));
"""
        tests = json.loads(subprocess.check_output(["node", "-e", src], text=True))
        self.assertEqual(len(tests), 1525)
        for k, b, e in tests:
            temp = [(1+b/100)**2/2, 1.875, .5, .5, 1, 1]
            self.assertEqual(e["transfer"], k/32)
            self.assertAlmostEqual(sum(e["gains"]), 0, places=12)
            for i, t in enumerate(temp):
                self.assertAlmostEqual(e["temp"][i], t, places=12)
                self.assertAlmostEqual(e["gains"][i], k*(sum(temp)-6*t)/16, places=12)
                self.assertLess(abs(e["gains"][i]), 10)

    def test_drag(self):
        lo, hi = profile.drag_interval()
        with localcontext() as ctx:
            ctx.prec = 85
            value = 2*(1-D(-2).exp())
            self.assertLess(D(lo.numerator)/lo.denominator, value)
            self.assertGreater(D(hi.numerator)/hi.denominator, value)
            self.assertLess(hi-lo, Q(1, 10**25))

    def test_invalid(self):
        for change in ({"omega_mid": False}, {"normal_mach": 1}, {"heat_tolerance": 0},
                       {"stations": [2]}, {"query": "0"}, {"fluid_range": [0, 3]},
                       {"probe": {"time": 1, "reading": 20, "error": 1}}, {"probe": None},
                       {"probe": {"time": 0, "reading": 1, "error": 0}}, {"unknown": 1}):
            with self.assertRaises(ValueError):
                profile.experiment(dict(case(), **change))

    def test_demo(self):
        html = (EXAMPLES / "coupled.html").read_text(encoding="utf-8")
        src = html.split('<script id="calculation">')[1].split("</script>")[0]
        src += """
const tests=[];
for(const m of [1.05,1.5,2,4.65,5]) for(const sign of [-1,0,1]) for(const n of [1,2,8]) {
  const a = sign*0.37;
  const values = Array.from({length:1024},(_,i)=>profile(i/1024,n,a));
  const taps = [0,.25,.5,.75,1].map(y=>profile(y,n,a));
  const mean = values.reduce((x,y)=>x+y)/values.length;
  for(const probe of [false,true]) for(const t of [.05,.45,1]) for(const d of [0,.1,.5]) {
    tests.push([m,n,a,probe,t,d,model(m,n,a,probe,t,d),mean,taps]);
  }
}
console.log(JSON.stringify(tests));
"""
        tests = json.loads(subprocess.check_output(["node", "-e", src], text=True))
        self.assertEqual(len(tests), 810)
        for m, n, a, on, t, d, v, mean, taps in tests:
            ratio = 3*m*m/(m*m+2)
            h = m*((4*m*m-1)/(6*ratio)-ratio/2)
            self.assertAlmostEqual(h, v["H"], places=12)
            self.assertAlmostEqual(1, mean, places=12)
            self.assertTrue(all(abs(x-1) < 1e-12 for x in taps))
            curl = -8*math.pi*n*m*a
            self.assertAlmostEqual(v["omega"], curl, places=12)
            self.assertAlmostEqual(v["omegaDown"], curl/ratio, places=12)
            self.assertAlmostEqual(v["radius"], min(1, 2*d/t) if on else 1)
            for key, u in (("left", v["lo"]), ("right", v["hi"])):
                if on:
                    self.assertLessEqual(abs(1+u*t-v["reading"]), d+1e-13)
                goal = [h, 2*(1-math.exp(-2)), 2+2*u, 6-2*u, 1]
                self.assertEqual(len(v[key]), 5)
                for actual, expected in zip(v[key], goal):
                    self.assertAlmostEqual(actual, expected, places=12)


if __name__ == "__main__":
    unittest.main()
