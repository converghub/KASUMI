import ImpactRiemann
import ImpactBounds

/-! Posterior estimates from any nonnegative trial excess pressure. Only
one scalar velocity residual is required. The load has an explicit lower
secant bound, including when its squared impedance has zero slope. -/
noncomputable section
namespace Kasumi.Impact
open Set

variable (b : Load) {x y : ℝ}

namespace Load

theorem secant (hx : 0 ≤ x) (hxy : x ≤ y) :
    y-x ≤ 2*b.Z y*(b.v y - b.v x) := by
  have hy := hx.trans hxy
  have h : (2*x*b.Z y)^2 ≤ ((x+y)*b.Z x)^2 := by
    rw [mul_pow,mul_pow (x+y),b.Z_sq hx,b.Z_sq hy]
    have a := mul_nonneg (sq_nonneg (y-x)) (add_nonneg b.pos.le (mul_nonneg b.slope hx))
    linarith only [a,mul_nonneg (mul_nonneg hx b.pos.le) (sub_nonneg.mpr hxy)]
  have t : 2*x*b.Z y ≤ (x+y)*b.Z x := by
    nlinarith [mul_nonneg (add_nonneg hx hy) (b.Z_pos hx).le]
  rw [mul_sub,mul_assoc,b.Zv hy,v,←mul_div_assoc,le_sub_comm,div_le_iff₀ (b.Z_pos hx)]
  linarith only [t]

end Load

variable (i : Incident)

namespace Incident

theorem increment (hx : 0 ≤ x) (hxy : x ≤ y) :
    b.v y - b.v x ≤ i.residual b y - i.residual b x := by
  have h := i.post.curve_strict.monotoneOn (i.domain hx) (i.domain (hx.trans hxy))
    (sub_le_sub_right hxy i.d)
  unfold residual
  linarith only [h]

end Incident

namespace Load

theorem absolute (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x-y| ≤ 2*b.Z (max x y)*|b.v x - b.v y| := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm x,abs_sub_comm (b.v x),abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (b.strict.monotoneOn hx hy h)),max_eq_right h]
    exact b.secant hx h
  rw [abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr (b.strict.monotoneOn hy hx h)),max_eq_left h]
  exact b.secant hy h

end Load

namespace Incident

theorem velocity_error (hx : 0 ≤ x) :
    |b.v x - b.v (i.star b)| ≤ |i.residual b x| := by
  have hp := (i.star_pos b).le
  rcases le_total x (i.star b) with h|h
  · have t := i.increment b hx h
    rw [i.star_eq] at t
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (b.strict.monotoneOn hx hp h)),
      abs_of_nonpos ((i.compare_low b hx).mp h)]
    simpa only [zero_sub] using t
  have t := i.increment b hp h
  rw [i.star_eq] at t
  rw [abs_of_nonneg (sub_nonneg.mpr (b.strict.monotoneOn hp hx h)),
    abs_of_nonneg ((i.compare_high b hx).mp h)]
  simpa only [sub_zero] using t

theorem pressure_error (hx : 0 ≤ x) :
    |x - i.star b| ≤ 2*b.Z (max x (i.high b))*|i.residual b x| :=
  (b.absolute hx (i.star_pos b).le).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left
      (b.Z_mono (max_le_max le_rfl (i.star_bound b))) zero_le_two)
      (i.velocity_error b hx) (abs_nonneg _)
      (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))

theorem orientation (a : Solid.Material) :
    (Solid.load a).v (i.star (Solid.load a)) < a.c ↔
      0 < i.residual (Solid.load a) (Solid.impedance a * a.c) := by
  have h := (i.strict (Solid.load a)).lt_iff_lt (i.star_pos (Solid.load a)).le
    (mul_pos (Solid.impedance_pos a) a.speed).le
  rw [i.star_eq] at h
  rw [Solid.load_v,div_lt_iff₀ (Solid.impedance_pos a),mul_comm a.c]
  exact h.symm

def radius (x : ℝ) := 2*b.Z (max x (i.high b))*|i.residual b x|
def lower (x : ℝ) := max 0 (x-i.radius b x)
def upper (x : ℝ) := x + i.radius b x

theorem enclose (hx : 0 ≤ x) :
    i.star b ∈ Icc (i.lower b x) (i.upper b x) := by
  have h : |x-i.star b| ≤ i.radius b x := i.pressure_error b hx
  rw [abs_le] at h
  exact ⟨max_le (i.star_pos b).le (by linarith only [h]),by unfold upper;linarith only [h]⟩

theorem propagate (a : Fluid) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₀ : i.residual a.load x ≤ 0) (h₁ : 0 ≤ i.residual a.load y) :
    let p := i.star a.load
    a.v p ∈ Icc (a.v x) (a.v y) ∧ a.s p ∈ Icc (a.s x) (a.s y) ∧
    a.heat p ∈ Icc (a.heat x) (a.heat y) ∧
    |a.heat p - (a.heat x + a.heat y)/2| ≤ (a.heat y-a.heat x)/2 := by
  intro p
  obtain ⟨hl,hh⟩ := (i.bracket a.load hx hy).mpr ⟨h₀,h₁⟩
  have h := (i.star_pos a.load).le
  have hp : a.heat x ≤ a.heat p := a.heat_strict.monotoneOn hx h hl
  have hq : a.heat p ≤ a.heat y := a.heat_strict.monotoneOn h hy hh
  rw [←a.load_v,←a.load_v,←a.load_v]
  exact ⟨⟨a.load.strict.monotoneOn hx h hl,a.load.strict.monotoneOn h hy hh⟩,
    ⟨a.s_le hl,a.s_le hh⟩,⟨hp,hq⟩,abs_le.mpr ⟨by linarith only [hp],by linarith only [hq]⟩⟩

theorem heat_error (a : Fluid) (hx : 0 ≤ x) :
    let l := i.lower a.load x
    let r := i.upper a.load x
    |a.heat (i.star a.load) - (a.heat l + a.heat r)/2| ≤ (a.heat r-a.heat l)/2 := by
  obtain ⟨hl,hh⟩ := i.enclose a.load hx
  have hp : 0 ≤ i.lower a.load x := le_max_left _ _
  have hq := (i.star_pos a.load).le.trans hh
  exact (i.propagate a hp hq ((i.compare_low a.load hp).mp hl)
    ((i.compare_high a.load hq).mp hh)).2.2.2

end Incident

end Kasumi.Impact
#print axioms Kasumi.Impact.Load.secant
#print axioms Kasumi.Impact.Incident.increment
#print axioms Kasumi.Impact.Load.absolute
#print axioms Kasumi.Impact.Incident.velocity_error
#print axioms Kasumi.Impact.Incident.pressure_error
#print axioms Kasumi.Impact.Incident.orientation
#print axioms Kasumi.Impact.Incident.enclose
#print axioms Kasumi.Impact.Incident.propagate
#print axioms Kasumi.Impact.Incident.heat_error
