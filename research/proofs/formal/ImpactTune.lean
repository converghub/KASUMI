import ImpactRecovery
import ImpactLedger

/-! Build admissible experiments from physical inputs, including all
strictly supersonic incident strengths and all nonnegative flow Mach
numbers. The longitudinal sound speed of the solid is a free parameter. -/
noncomputable section
namespace Kasumi.Impact
open Coupled

def recordShot (a : Fluid) (hp : 0 ≤ a.p) {d : ℝ} (hd : 0 < d) : Shot where
  ρ := a.ρ
  p := a.p
  d := d
  K := a.K d
  e := internal a
  θ := temperature a
  density := a.density
  pressure := hp
  rise := hd
  strong := by
    have hA : a.p ≤ a.A :=
      (le_add_of_nonneg_right a.g.stiff).trans (le_mul_of_one_le_left a.P_pos.le
        a.g.exponent.le)
    exact add_lt_add_of_le_of_lt hA (lt_mul_of_one_lt_left hd a.B_gt)
  warm := temperature_pos a

theorem record_fits (a : Fluid) (hp : 0 ≤ a.p) {d : ℝ} (hd : 0 < d) :
    Fits (recordShot a hp hd) a := ⟨rfl,rfl,rfl,rfl,rfl⟩

structure Design (o : Shot) where
  fluid : StiffPhase.EOS
  active : 0 < o.p + fluid.pInf
  c : ℝ
  faster : o.piston < c
  Z : ℝ
  positive : 0 < Z
  base : ℝ
  warm : 0 < base
  depth : ℝ
  deep : 0 < depth
  f : ℝ → ℝ
  g : ℝ → ℝ
  smooth_f : ContDiff ℝ 2 f
  smooth_g : ContDiff ℝ 2 g

variable {o : Shot} (D : Design o)

namespace Design

def seed : Fluid := ⟨D.fluid,1,o.p,zero_lt_one,D.active⟩

def liquid : Fluid where
  g := D.fluid
  ρ := o.Z^2 / D.seed.K o.d
  p := o.p
  density := div_pos (sq_pos_of_pos o.Z_pos) (D.seed.K_pos o.rise.le)
  pressure := D.active

theorem speed_pos : 0 < D.c := (div_pos o.rise o.Z_pos).trans D.faster

def solid : Solid.Material :=
  ⟨D.Z/D.c,D.c,o.p,D.base,div_pos D.positive D.speed_pos,D.speed_pos,o.pressure,D.warm⟩

theorem liquid_eq : D.liquid.Z o.d = o.Z := by
  change Real.sqrt (o.Z^2 / D.seed.K o.d * D.seed.K o.d) = _
  rw [div_mul_cancel₀ _ (D.seed.K_pos o.rise.le).ne',Real.sqrt_sq o.Z_pos.le]

theorem solid_eq : Solid.impedance D.solid = D.Z :=
  div_mul_cancel₀ _ D.speed_pos.ne'

def bench : Bench o :=
  ⟨D.liquid,D.solid,D.depth,D.deep,rfl,rfl,D.liquid_eq,D.f,D.g,D.smooth_f,D.smooth_g⟩

theorem stiffer :
    0 ≤ D.bench.incoming.delta D.bench.load ↔ o.Z ≤ D.Z := by
  rw [Incident.delta,sub_nonneg,Incident.reflect,Bench.load,Solid.load_Z]
  change D.liquid.Z o.d ≤ Solid.impedance D.solid ↔ _
  rw [D.liquid_eq,D.solid_eq]

theorem returning :
    D.bench.incoming.delta D.bench.load = 0 ↔ o.Z = D.Z := by
  rw [Incident.delta,sub_eq_zero,Incident.matched,Bench.load,Solid.load_Z]
  change Solid.impedance D.solid = D.liquid.Z o.d ↔ _
  rw [D.liquid_eq,D.solid_eq,eq_comm]

theorem oriented (hz : o.Z ≤ D.Z) : D.bench.front < D.bench.solid.c := by
  have h := D.stiffer.mpr hz
  have t : 0 ≤ D.bench.incoming.post.v (D.bench.incoming.delta D.bench.load) :=
    div_nonneg h (D.bench.incoming.post.Z_pos h).le
  rw [Bench.front,D.bench.incoming.speed_shock D.bench.load h,D.bench.match_speed]
  exact (sub_le_self _ t).trans_lt D.faster

end Design

namespace Bench

theorem delay (B : Bench o) : B.arrival < B.returnTime := by
  obtain ⟨x,hx⟩ := o.exists_exponent
  have m := (B.data (Shot.fits hx)).delay
  rwa [B.time,B.back] at m

end Bench

def study {B : Bench o} (hs : B.front < B.solid.c) {s t : ℝ}
    (early : s < 0) (late : B.arrival < t)
    (safe : t ≤ B.returnTime ∨ B.incoming.delta B.load = 0)
    (r : ℝ) (hr : 0 ≤ r) : Study B where
  start := s
  finish := t
  left := o.speed * s - r
  right := B.depth + B.solid.c * (t - B.arrival) + r
  early := early
  late := late
  safe := safe
  initial := sub_le_self _ hr
  final := le_add_of_nonneg_right hr
  oriented := hs

namespace Design

def run (hz : o.Z ≤ D.Z) {s : ℝ} (hs : s < 0) : Study D.bench :=
  study (D.oriented hz) hs D.bench.delay (.inl le_rfl) 1 zero_le_one

theorem liquid_gate (hz : o.Z ≤ D.Z) {a : Fluid} (h : Fits o a) :
    Film.Nonexpanding (D.bench.data h) := by
  rw [Film.Nonexpanding,D.bench.transmission]
  exact D.stiffer.mpr hz

end Design

end Kasumi.Impact
#print axioms Kasumi.Impact.record_fits
#print axioms Kasumi.Impact.Design.speed_pos
#print axioms Kasumi.Impact.Design.liquid_eq
#print axioms Kasumi.Impact.Design.solid_eq
#print axioms Kasumi.Impact.Design.stiffer
#print axioms Kasumi.Impact.Design.returning
#print axioms Kasumi.Impact.Design.oriented
#print axioms Kasumi.Impact.Bench.delay
#print axioms Kasumi.Impact.Design.liquid_gate
