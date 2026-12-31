import ImpactEchoCross
import ImpactShot

/-! Restore the dimensions of the post-impact gas. All scales are
fixed by the first mechanical measurement alone. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable (o : Shot)

def modulus := o.K - o.d/2
def halfWidth := (o.d/2) / modulus o
def scale := Real.sqrt (modulus o / (o.ρ*o.r))
def coord (x : ℝ) := halfWidth o - x / modulus o
def pressure (z : ℝ) := o.d/2 - modulus o*z
def incident (a : Fluid) : Incident := ⟨a,o.d,o.rise⟩

theorem modulus_pos : 0 < modulus o := by
  unfold modulus
  linarith [o.d_lt,o.rise]

theorem positive : 0 < halfWidth o := div_pos (half_pos o.rise) (modulus_pos o)

theorem scale_pos : 0 < scale o :=
  Real.sqrt_pos.mpr (div_pos (modulus_pos o)
    (mul_pos o.density (zero_lt_one.trans o.r_gt)))

theorem width_eq : modulus o * halfWidth o = o.d/2 := mul_div_cancel₀ _ (modulus_pos o).ne'

theorem coordinate (x : ℝ) : pressure o (coord o x) = x := by
  rw [pressure,coord,mul_sub,width_eq,mul_div_cancel₀ _ (modulus_pos o).ne']
  ring

theorem inverse (z : ℝ) : coord o (pressure o z) = z := by
  rw [coord,pressure,sub_div,mul_div_cancel_left₀ _ (modulus_pos o).ne',←halfWidth]
  ring

theorem order : StrictAnti (pressure o) :=
  fun _ _ h => sub_lt_sub_left (mul_lt_mul_of_pos_left h (modulus_pos o)) _

theorem limits :
    pressure o (-halfWidth o) = o.d ∧ pressure o 0 = o.d/2 ∧ pressure o (halfWidth o) = 0 := by
  simp only [pressure,mul_neg,width_eq,mul_zero,sub_zero,sub_self]
  exact ⟨by ring,trivial,trivial⟩

theorem in_domain {x : ℝ} (hx : 0 ≤ x) (hd : x ≤ o.d) :
    coord o x ∈ Icc (-halfWidth o) (halfWidth o) := by
  exact ⟨(order o).le_iff_le.mp (by rw [coordinate,(limits o).1]; exact hd),
    (order o).le_iff_le.mp (by rw [coordinate,(limits o).2.2]; exact hx)⟩

variable {o} {a b : Fluid} {x : ℝ} (ha : Fits o a)

include ha

theorem admissible : a.g.γ * halfWidth o < 1 := by
  rw [halfWidth,←mul_div_assoc,div_lt_iff₀ (modulus_pos o),one_mul,modulus,←ha.secant,
    Fluid.K,Fluid.B]
  linarith only [a.A_pos]

omit ha in
theorem shapes (hb : Fits o b) (h : a.g.γ < b.g.γ) :
    Range a.g.γ b.g.γ (halfWidth o) := ⟨a.g.exponent,h,positive o,admissible hb⟩

theorem post_density : (incident o a).post.ρ = o.ρ * o.r := by
  change a.ρ * a.r o.d = _
  rw [ha.density,ha.r]

theorem post_modulus :
    (incident o a).post.A = modulus o * (1+a.g.γ*halfWidth o) := by
  rw [mul_add,mul_one,mul_left_comm _ a.g.γ,width_eq,Fluid.A,(incident o a).effective]
  change a.g.γ * (a.P+o.d) = _
  rw [modulus,←ha.secant,Fluid.K,Fluid.B,Fluid.A]
  ring

theorem post_speed :
    (incident o a).post.c = scale o * Real.sqrt (1+a.g.γ*halfWidth o) := by
  have hu := div_pos (modulus_pos o) (mul_pos o.density (zero_lt_one.trans o.r_gt))
  rw [Fluid.c,scale,←Real.sqrt_mul hu.le,post_density ha,post_modulus ha,div_mul_eq_mul_div]

theorem state_ratio :
    1+(x-o.d)/(incident o a).post.P =
      (1-a.g.γ*coord o x)/(1+a.g.γ*halfWidth o) := by
  have hc := post_modulus ha
  change a.g.γ * (incident o a).post.P = _ at hc
  have hv := (incident o a).post.P_pos
  have hm := modulus_pos o
  have hg := zero_lt_one.trans a.g.exponent
  have hh := positive o
  have hq : 0 < 1+a.g.γ*halfWidth o := by positivity
  rw [eq_div_iff hq.ne',coord]
  field_simp
  linear_combination (o.d-x)*hc + (2*a.g.γ*(incident o a).post.P)*width_eq o

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.modulus_pos
#print axioms Kasumi.Impact.Echo.positive
#print axioms Kasumi.Impact.Echo.scale_pos
#print axioms Kasumi.Impact.Echo.width_eq
#print axioms Kasumi.Impact.Echo.coordinate
#print axioms Kasumi.Impact.Echo.inverse
#print axioms Kasumi.Impact.Echo.order
#print axioms Kasumi.Impact.Echo.limits
#print axioms Kasumi.Impact.Echo.in_domain
#print axioms Kasumi.Impact.Echo.admissible
#print axioms Kasumi.Impact.Echo.shapes
#print axioms Kasumi.Impact.Echo.post_density
#print axioms Kasumi.Impact.Echo.post_modulus
#print axioms Kasumi.Impact.Echo.post_speed
#print axioms Kasumi.Impact.Echo.state_ratio
