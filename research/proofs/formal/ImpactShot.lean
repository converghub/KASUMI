import ImpactShapeCap
import ImpactCaloric
import ImpactTest

/-! Inversion with positive density, upstream temperature and compression,
nonnegative physical pressure and stiffening. The post-shock temperature is
deliberately absent. Both caloric offsets and heat capacities are unknown. -/
noncomputable section
namespace Kasumi.Impact
open Set

def internal (a : Fluid) := (a.P / (a.g.γ - 1) + a.g.pInf) / a.ρ + a.g.q
def temperature (a : Fluid) := a.P / ((a.g.γ - 1) * a.ρ) / a.g.cv

theorem temperature_pos (a : Fluid) : 0 < temperature a :=
  div_pos (div_pos a.P_pos (mul_pos (sub_pos.mpr a.g.exponent) a.density)) a.g.capacity

structure Shot where
  ρ : ℝ
  p : ℝ
  d : ℝ
  K : ℝ
  e : ℝ
  θ : ℝ
  density : 0 < ρ
  pressure : 0 ≤ p
  rise : 0 < d
  strong : p + d < K
  warm : 0 < θ

variable (o : Shot)

namespace Shot

def G := (o.K - o.d/2)/(o.p + o.d/2)
def allowed : Set ℝ := {g | 1 < g ∧ g ≤ o.G ∧ (o.p = 0 → g < o.G)}
def shift (g : ℝ) := (o.K - (g + 1)/2*o.d)/g
def Z := Real.sqrt (o.ρ * o.K)
def r := o.K / (o.K - o.d)
def speed := o.Z / o.ρ
def piston := o.d / o.Z
def factor := o.speed * o.K / (2 * o.r^2)
def loss (g : ℝ) := o.factor * Shape.F g o.r

theorem d_lt : o.d < o.K := lt_of_le_of_lt (le_add_of_nonneg_left o.pressure) o.strong
theorem K_pos : 0 < o.K := o.rise.trans o.d_lt
theorem Z_pos : 0 < o.Z := Real.sqrt_pos.mpr (mul_pos o.density o.K_pos)
theorem r_gt : 1 < o.r :=
  (one_lt_div (sub_pos.mpr o.d_lt)).mpr (sub_lt_self _ o.rise)
theorem factor_pos : 0 < o.factor :=
  div_pos (mul_pos (div_pos o.Z_pos o.density) o.K_pos)
    (mul_pos (by norm_num) (sq_pos_of_pos (zero_lt_one.trans o.r_gt)))
theorem mid_pos : 0 < o.p + o.d/2 := add_pos_of_nonneg_of_pos o.pressure (half_pos o.rise)
theorem G_gt : 1 < o.G :=
  (one_lt_div o.mid_pos).mpr (by linarith [o.strong])
theorem cap (h : o.p = 0) : o.G = (o.r + 1)/(o.r - 1) := by
  have hp := sub_pos.mpr o.d_lt
  have hd := o.rise
  have e := sub_pos.mpr o.r_gt
  unfold G r at *
  rw [h]
  field_simp
  ring

theorem open_allowed : Ioo 1 o.G ⊆ o.allowed :=
  fun _ h => ⟨h.1,h.2.le,fun _ => h.2⟩
theorem closed_bound : o.allowed ⊆ Ioc 1 o.G :=
  fun _ h => ⟨h.1,h.2.1⟩
theorem range_pos (h : 0 < o.p) : o.allowed = Ioc 1 o.G :=
  Subset.antisymm o.closed_bound (fun _ t => ⟨t.1,t.2,fun hp => (h.ne' hp).elim⟩)
theorem range_zero (h : o.p = 0) : o.allowed = Ioo 1 o.G :=
  Subset.antisymm (fun _ t => ⟨t.1,t.2.2 h⟩) o.open_allowed
theorem exists_exponent : ∃ g, g ∈ o.allowed := by
  obtain ⟨x,hx,hy⟩ := exists_between o.G_gt
  exact ⟨x,o.open_allowed ⟨hx,hy⟩⟩

end Shot

variable {o} {g : ℝ}

namespace Shot

theorem shift_bounds (hg : g ∈ o.allowed) : o.p ≤ o.shift g ∧ 0 < o.shift g := by
  have hp := zero_lt_one.trans hg.1
  have h : o.p ≤ o.shift g := by
    rw [shift,le_div_iff₀ hp]
    linarith only [(le_div_iff₀ o.mid_pos).mp hg.2.1]
  refine ⟨h,?_⟩
  rcases o.pressure.eq_or_lt with e | e
  · rw [shift,lt_div_iff₀ hp]
    have j := (lt_div_iff₀ o.mid_pos).mp (hg.2.2 e.symm)
    rw [←e] at j
    linarith only [j]
  exact e.trans_le h

def material (o : Shot) (g : ℝ) (hg : g ∈ o.allowed) : Fluid where
  g := {
    γ := g
    pInf := o.shift g - o.p
    q := o.e - (o.shift g / (g-1) + (o.shift g - o.p)) / o.ρ
    cv := o.shift g / ((g-1)*o.ρ) / o.θ
    exponent := hg.1
    stiff := sub_nonneg.mpr (shift_bounds hg).1
    capacity := div_pos (div_pos (shift_bounds hg).2
      (mul_pos (sub_pos.mpr hg.1) o.density)) o.warm }
  ρ := o.ρ
  p := o.p
  density := o.density
  pressure := by
    change 0 < o.p + (o.shift g - o.p)
    rw [add_sub_cancel]
    exact (shift_bounds hg).2

end Shot

structure Fits (o : Shot) (a : Fluid) : Prop where
  density : a.ρ = o.ρ
  pressure : a.p = o.p
  secant : a.K o.d = o.K
  energy : internal a = o.e
  warm : temperature a = o.θ

namespace Shot

theorem material_P (hg : g ∈ o.allowed) : (o.material g hg).P = o.shift g := by
  change o.p + (o.shift g - o.p) = _
  ring

theorem fits (hg : g ∈ o.allowed) : Fits o (o.material g hg) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · rw [Fluid.K,Fluid.A,Fluid.B,material_P]
    change g * o.shift g + (g+1)/2 * o.d = _
    rw [shift,mul_div_cancel₀ _ (zero_lt_one.trans hg.1).ne']
    ring
  · rw [internal,material_P]
    simp only [material]
    ring
  rw [temperature,material_P]
  let q := o.shift g / ((g-1)*o.ρ)
  have hp : 0 < q := div_pos (shift_bounds hg).2 (mul_pos (sub_pos.mpr hg.1) o.density)
  change q / (q/o.θ) = o.θ
  field_simp [o.warm.ne']

end Shot

variable {a b : Fluid}

namespace Fits

theorem shift (h : Fits o a) : o.shift a.g.γ = a.P := by
  rw [Shot.shift,←h.secant,Fluid.K,Fluid.A,Fluid.B,add_sub_cancel_right,
    mul_div_cancel_left₀ _ (zero_lt_one.trans a.g.exponent).ne']

theorem allowed (h : Fits o a) : a.g.γ ∈ o.allowed := by
  refine ⟨a.g.exponent,(le_div_iff₀ o.mid_pos).mpr ?_,fun he => (lt_div_iff₀ o.mid_pos).mpr ?_⟩
  · have hc := mul_nonneg (zero_lt_one.trans a.g.exponent).le a.g.stiff
    rw [←h.pressure,←h.secant,Fluid.K,Fluid.A,Fluid.B,Fluid.P]
    linarith only [hc]
  have hc := mul_pos (zero_lt_one.trans a.g.exponent) a.P_pos
  rw [he,←h.secant,Fluid.K,Fluid.A,Fluid.B]
  linarith only [hc]

end Fits

theorem material_ext (hg : a.g.γ = b.g.γ) (hp : a.g.pInf = b.g.pInf)
    (hq : a.g.q = b.g.q) (hc : a.g.cv = b.g.cv)
    (hr : a.ρ = b.ρ) (h : a.p = b.p) : a = b := by
  obtain ⟨⟨_,_,_,_,_,_,_⟩,_,_,_,_⟩ := a
  obtain ⟨⟨_,_,_,_,_,_,_⟩,_,_,_,_⟩ := b
  dsimp only at *
  congr 2

namespace Fits

theorem recover (h : Fits o a) : o.material a.g.γ h.allowed = a := by
  refine material_ext rfl ?_ ?_ ?_ h.density.symm h.pressure.symm
  · change o.shift a.g.γ - o.p = a.g.pInf
    rw [h.shift,←h.pressure,Fluid.P,add_sub_cancel_left]
  · simp only [Shot.material,h.shift,←h.density,←h.pressure,←h.energy,internal,Fluid.P]
    ring
  simp only [Shot.material,h.shift,←h.density,←h.warm,temperature]
  have hg := sub_pos.mpr a.g.exponent
  field_simp [a.density.ne',a.P_pos.ne',a.g.capacity.ne']
  ring

theorem unique (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ = b.g.γ) : a = b := by
  trans o.material a.g.γ ha.allowed
  · exact ha.recover.symm
  have he : (⟨a.g.γ,ha.allowed⟩ : {g // g ∈ o.allowed}) = ⟨b.g.γ,hb.allowed⟩ := Subtype.ext hg
  exact (congrArg (fun x : {g // g ∈ o.allowed} => o.material x.1 x.2) he).trans hb.recover

theorem r (h : Fits o a) : a.r o.d = o.r := by rw [Fluid.r,h.secant,Shot.r]
theorem Z (h : Fits o a) : a.Z o.d = o.Z := by
  rw [Fluid.Z,h.density,h.secant,Shot.Z]
theorem s (h : Fits o a) : a.s o.d = o.speed := by rw [Fluid.s,h.Z,h.density,Shot.speed]
theorem v (h : Fits o a) : a.v o.d = o.piston := by rw [Fluid.v,h.Z,Shot.piston]

theorem heat (h : Fits o a) : a.heat o.d = o.loss a.g.γ := by
  rw [Shape.flux a o.rise,h.s,h.r,h.secant]
  rfl

theorem heat_strict (ha : Fits o a) (hb : Fits o b) (h : a.g.γ < b.g.γ) :
    a.heat o.d < b.heat o.d :=
  caloric_strict o.rise (ha.density.trans hb.density.symm) (ha.secant.trans hb.secant.symm) h

theorem heat_iff (ha : Fits o a) (hb : Fits o b) :
    a.heat o.d = b.heat o.d ↔ a = b := by
  refine ⟨fun he => ?_,fun e => congrArg (fun x : Fluid => x.heat o.d) e⟩
  rcases lt_trichotomy a.g.γ b.g.γ with h|h|h
  · exact ((ha.heat_strict hb h).ne he).elim
  · exact ha.unique hb h
  exact ((hb.heat_strict ha h).ne he.symm).elim

end Fits

end Kasumi.Impact
#print axioms Kasumi.Impact.temperature_pos
#print axioms Kasumi.Impact.Shot.d_lt
#print axioms Kasumi.Impact.Shot.K_pos
#print axioms Kasumi.Impact.Shot.Z_pos
#print axioms Kasumi.Impact.Shot.r_gt
#print axioms Kasumi.Impact.Shot.factor_pos
#print axioms Kasumi.Impact.Shot.mid_pos
#print axioms Kasumi.Impact.Shot.G_gt
#print axioms Kasumi.Impact.Shot.cap
#print axioms Kasumi.Impact.Shot.open_allowed
#print axioms Kasumi.Impact.Shot.closed_bound
#print axioms Kasumi.Impact.Shot.range_pos
#print axioms Kasumi.Impact.Shot.range_zero
#print axioms Kasumi.Impact.Shot.exists_exponent
#print axioms Kasumi.Impact.Shot.shift_bounds
#print axioms Kasumi.Impact.Shot.material_P
#print axioms Kasumi.Impact.Shot.fits
#print axioms Kasumi.Impact.Fits.shift
#print axioms Kasumi.Impact.Fits.allowed
#print axioms Kasumi.Impact.material_ext
#print axioms Kasumi.Impact.Fits.recover
#print axioms Kasumi.Impact.Fits.unique
#print axioms Kasumi.Impact.Fits.r
#print axioms Kasumi.Impact.Fits.Z
#print axioms Kasumi.Impact.Fits.s
#print axioms Kasumi.Impact.Fits.v
#print axioms Kasumi.Impact.Fits.heat
#print axioms Kasumi.Impact.Fits.heat_strict
#print axioms Kasumi.Impact.Fits.heat_iff
