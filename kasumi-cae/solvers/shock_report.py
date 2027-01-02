"""Physical-unit diagnostics for the compressible finite-volume cases."""

import csv
import json

import numpy as np

from .shock_bounds import blend_certificate, certify_mixing, pair_mixing


def generated(model, initial, w):
    """Measured H variation plus advected H across all open boundaries."""
    end = model.integrals(w)
    return end[6] - initial[6] + model.book.adv_h


def audit(model, initial, w, scale):
    """Write physical ledger entries and nondimensional conservation data."""
    end = model.integrals(w)
    b = model.book
    res = model.book.residuals(initial, end)
    return {
        "balance_order": [
            "mass",
            "momentum_1",
            "momentum_2",
            "total_energy",
            "tracer",
            "internal",
            "excess",
        ],
        "initial_nd": initial.tolist(),
        "end_nd": end.tolist(),
        "outward_nd": [*b.out.tolist(), float(b.phi), float(b.phi_h)],
        "residual_nd": res.tolist(),
        "steps": model.steps,
        "rejected_steps": model.rejections,
        "first_order_retries": model.fallbacks,
        "stage_minima_nd": {
            "rho": float(model.min_density),
            "p": float(model.min_pressure),
            "z": float(model.min_z),
        },
        "budget_si": {
            "net_internal": float((end[5] - initial[5] + b.adv) * scale),
            "net_excess": float((end[6] - initial[6] + b.adv_h) * scale),
            "internal_change": float((end[5] - initial[5]) * scale),
            "excess_change": float((end[6] - initial[6]) * scale),
            **{
                k: float(v * scale)
                for k, v in vars(b).items()
                if k not in ("out", "wall")
            },
        },
    }


class Output:
    def __init__(self, p, folder, progress):
        self.p, self.folder, self.progress = p, folder, progress
        self.case, self.n = p["case"], p["nx"]
        self.g, self.l = p["gamma"], p["length"]
        self.pressure, self.temp = p["p0"], p["T0"]
        self.speed = (p["gas_R"] * self.temp) ** 0.5
        self.time = self.l / self.speed
        self.rho = self.pressure / self.speed**2
        self.high = p["scheme"] == "muscl"
        self.dim = 1 if self.case == "tube" else 2
        self.scale = self.pressure * self.l
        self.unit = "J/m²"
        if self.case == "wedge":
            self.scale *= self.speed
            self.unit = "W/m"
        elif self.case == "vortex":
            self.scale *= self.l
            self.unit = "J/m"
        self.metrics, self.checks, self.fields = [], [], []
        self.notes, self.curves, self.arrays = [], [], {}
        self.scope = ""
        self.budget = {"case": self.case, "energy_unit": self.unit, "runs": {}}
        self.last_fraction = 0.0

    def update(self, fraction, msg):
        if fraction - self.last_fraction >= 0.02:
            self.progress(0.03 + 0.91 * fraction, msg)
            self.last_fraction = fraction

    def watch(self, time, w):
        """Sees every accepted state. A saved run needs only the last."""

    def metric(self, name, label, unit, value):
        self.metrics.append([name, label, unit, float(value)])

    def check(self, label, value, limit, unit="", relation="<="):
        self.checks.append([label, float(value), relation, float(limit), unit])

    def curve(self, title, xname, yname, x, y):
        a = np.column_stack((x, y))
        if len(a) > 4000:
            a = a[np.linspace(0, len(a) - 1, 4000, dtype=int)]
        if len(a) >= 2:
            self.curves.append(
                {"title": title, "x": xname, "y": yname, "data": a.tolist()}
            )

    def csv(self, name, header, *cols):
        with (self.folder / name).open("w", encoding="utf-8", newline="") as f:
            out = csv.writer(f)
            out.writerow(header)
            out.writerows(zip(*cols, strict=True))

    def field(self, key, label, unit, data):
        self.fields.append([key, label, unit])
        self.arrays[key] = data

    def states(self, w, x, y):
        """Save SI fields. Rotate only the labels for a wedge-aligned frame."""
        if self.dim == 1:
            w = np.repeat(w[:, None, :], 2, axis=1)
        r, u, v, p, z = w
        self.arrays["x"] = self.l * x
        self.arrays["y"] = self.l * y
        speed = np.hypot(u, v)
        mach = speed * np.sqrt(r / (self.g * p))
        rev = z**self.g
        wedge = self.case == "wedge"
        self.field("pressure", "静圧", "Pa", p * self.pressure)
        self.field("temperature", "静温", "K", p / r * self.temp)
        self.field("mach", "マッハ数", "", mach)
        self.field("density", "密度", "kg/m³", r * self.rho)
        self.field("speed", "速さ", "m/s", speed * self.speed)
        self.field("ux", "壁面方向速度" if wedge else "速度 x", "m/s", u * self.speed)
        self.field("uy", "壁面法線速度" if wedge else "速度 y", "m/s", v * self.speed)
        self.field(
            "stagnation",
            "局所全圧",
            "Pa",
            self.pressure
            * p
            * (1 + 0.5 * (self.g - 1) * mach**2) ** (self.g / (self.g - 1)),
        )
        self.field("reversible", "等エントロピー基準温度", "K", rev / r * self.temp)
        self.field(
            "excess",
            "超過内部エネルギー",
            "J/kg",
            (p - rev) * self.speed**2 / ((self.g - 1) * r),
        )
        self.field(
            "entropy",
            "移流基準からの比エントロピー差",
            "J/(kg·K)",
            self.p["gas_R"] / (self.g - 1) * np.log(p / rev),
        )
        if self.case == "vortex":
            dx, dy = x[1] - x[0], y[1] - y[0]
            curl = np.gradient(v, dx, axis=1) - (
                np.roll(u, -1, 0) - np.roll(u, 1, 0)
            ) / (2 * dy)
            self.field("vorticity", "渦度", "1/s", curl / self.time)

    def record(self, name, model, start, w):
        data = audit(model, start, w, self.scale)
        self.budget["runs"][name] = data
        return data["budget_si"]

    def balances(self, model, start, w):
        b = self.record("main", model, start, w)
        unit = self.unit
        self.metric("heat", "圧縮基準からの正味超過", unit, b["net_excess"])
        self.metric(
            "cold",
            "等エントロピー基準の正味変化",
            unit,
            b["net_internal"] - b["net_excess"],
        )
        self.metric("work", "離散圧力仕事", unit, b["work"] + b["stream"])
        self.metric("llf", "Rusanov 速度拡散基準", unit, b["diffusion"])
        if model.spatial:
            self.metric("coupling", "空間進行の圧力補正", unit, b["coupling"])
        self.metric("flux", "面流束の補正", unit, b["correction"])
        self.metric("stage", "二段更新の補正", unit, b["stage"])
        self.metric("edge", "境界の補正", unit, b["adv"] - b["phi"])
        self.metric("steps", "受理した段数", "", model.steps)
        gap, limit = pair_mixing(w, self.g)
        self.metric(
            "merge", "隣接二セル平均で生じる最大超過", "J/m³", self.pressure * gap.max()
        )
        samples = w[[0, 1, 2, 4]]
        cap = certify_mixing(samples, self.g, self.pressure)
        self.budget["merge"] = cap
        self.csv(
            "mix-input.csv", ["rho_nd", "u_nd", "v_nd", "z_nd"], *samples.reshape(4, -1)
        )
        self.metric(
            "merge_cap", "同じ二セル平均の有理数上限", "J/m³", cap["upper_binary64"]
        )
        if model.packets is not None:
            upper = blend_certificate(
                model.packets, self.g, self.pressure, self.l, w[0].size, model.planar
            )
            measured = float(model.blend * self.scale)
            self.budget["blend"] = upper | {"measured": measured}
            self.csv(
                "blend.csv",
                ["bits", "rho_max", "z_min", "du2", "dv2", "dz2"],
                *zip(*model.packets),
            )
            self.metric("blend", "全段の最終平均による超過寄与", unit, measured)
            self.metric(
                "blend_cap", "同じ最終平均の有理数上限", unit, upper["upper_binary64"]
            )
            self.check(
                "最終平均の上下限超過",
                max(0.0, -measured, measured - upper["upper_binary64"]) / self.scale,
                5.0e-11,
            )
            self.notes.append(
                "最終平均の上限は、主計算の各受理段で保存した基本変数を実数として"
                "再構成し、二状態を等分したときの超過寄与の合計です。時間誤差全体の上限にはなりません。"
            )
        self.check(
            "二セル平均の上下限超過",
            max(0.0, -gap.min(), (gap - limit).max()) / max(1.0, float(limit.max())),
            1.0e-11,
        )
        runs = list(self.budget["runs"].values())
        residuals = np.abs([run["residual_nd"] for run in runs]).max(axis=0)
        self.check(
            "質量・運動量・全エネルギー・移流量の最大保存残差",
            residuals[:5].max(),
            5.0e-11,
        )
        self.check("内部エネルギーと超過の最大収支残差", residuals[5:].max(), 5.0e-11)
        self.check(
            "全段の最小圧力",
            self.pressure * min(r["stage_minima_nd"]["p"] for r in runs),
            1.0e-12,
            "Pa",
            ">=",
        )
        self.check(
            "全段の最小密度",
            self.rho * min(r["stage_minima_nd"]["rho"] for r in runs),
            1.0e-14,
            "kg/m³",
            ">=",
        )
        if model.rejections:
            self.notes.append(
                f"正値性か超音速条件を失った試行を {model.rejections} 回棄却しました。"
                f"再計算で一次流束を使った段数は {model.fallbacks} です。"
            )
        self.notes.extend(
            [
                "比熱一定の理想気体の非粘性モデルです。粘性、境界層、壁温、実在気体の効果は含みません。",
                "圧縮基準からの超過は衝撃波と数値混合の両方を含みます。Rusanov 拡散基準や保存残差を物理加熱の誤差上限には使えません。",
                "二セル平均の上限は、出力断面で隣接二セルを等体積で一度混合する操作だけに適用します。",
            ]
        )
        return b

    def finish(self):
        self.progress(0.97, "保存収支と出力場を検査中")
        scheme = (
            "MUSCL + " + ("HLL" if self.case == "wedge" else "HLLC")
            if self.high
            else "区分定数 Rusanov"
        )
        method = "壁面方向の空間進行" if self.case == "wedge" else "非定常"
        payload = {
            "dim": self.dim,
            "method": f"KASUMI {method}有限体積法・{scheme}・SSPRK2",
            "scope": self.scope,
            "fields": self.fields,
            "metrics": self.metrics,
            "checks": self.checks,
            "notes": self.notes,
            "curves": self.curves,
        }
        for a in self.arrays.values():
            if not np.isfinite(a).all():
                raise RuntimeError(
                    "出力場に非有限値があります。条件を見直してください。"
                )
        json.dumps(payload, allow_nan=False)
        (self.folder / "shock-budget.json").write_text(
            json.dumps(self.budget, indent=2, allow_nan=False, ensure_ascii=False)
            + "\n",
            encoding="utf-8",
        )
        np.savez(self.folder / "fields.npz", **self.arrays)
        self.progress(1.0, "流れと圧縮加熱の計算が完了")
        return payload
