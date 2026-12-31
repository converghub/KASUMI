import ImpactStiff
import Mathlib.Analysis.Calculus.DSlope

/-! Fixed-threshold inversion of the first contact. A trial is defined on the
closed calibration interval. Its endpoint values are bounds, even where no
admissible caloric material exists. Only a fitted gas defines a pressure. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Set Echo

def impedanceSq (o : Shot) (x g : ℝ) :=
  stiffDensity o * (o.K - o.d + (g+1)*x/2)

def compress (o : Shot) (x g : ℝ) :=
  o.piston - (x-o.d) / Real.sqrt (impedanceSq o x g)

def ref (o : Shot) (g : ℝ) := o.K + (g-1)*o.d/2
def sound (o : Shot) (g : ℝ) := Real.sqrt (ref o g / stiffDensity o)
def ratio (o : Shot) (x g : ℝ) := 1 + g*(x-o.d)/ref o g
def exponent (g : ℝ) := (g-1)/(2*g)

/-- The divided difference removes the singularity at the left endpoint. -/
def release (o : Shot) (x g : ℝ) :=
  let t := Real.log (ratio o x g)
  o.piston - sound o g * (t / g) * dslope Real.exp 0 (t * exponent g)

def trial (o : Shot) (x : ℝ) := if o.d ≤ x then compress o x else release o x
def margin (o : Shot) (L : Load) (x g : ℝ) := trial o x g - L.v x

variable {o : Shot} {a : Fluid} {L : Load} {x g l r : ℝ}

theorem allowed_closed (hg : g ∈ o.allowed) : g ∈ Icc 1 o.G :=
  ⟨hg.1.le,hg.2.1⟩

theorem allowed_between (hl : l ∈ o.allowed) (hr : r ∈ o.allowed)
    (hg : g ∈ Icc l r) : g ∈ o.allowed :=
  ⟨hl.1.trans_le hg.1,hg.2.trans hr.2.1,fun hp => hg.2.trans_lt (hr.2.2 hp)⟩

theorem impedance_positive (hx : o.d ≤ x) (hg : 1 ≤ g) : 0 < impedanceSq o x g := by
  have hp := o.rise.trans_le hx
  have h := zero_lt_one.trans_le hg
  exact mul_pos (stiff_density_pos o)
    (add_pos (sub_pos.mpr o.d_lt) (half_pos (mul_pos (add_pos h zero_lt_one) hp)))

theorem ref_positive (o : Shot) (hg : 1 ≤ g) : 0 < ref o g :=
  add_pos_of_pos_of_nonneg o.K_pos
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hg) o.rise.le) zero_le_two)

theorem sound_positive (o : Shot) (hg : 1 ≤ g) : 0 < sound o g :=
  Real.sqrt_pos.mpr (div_pos (ref_positive o hg) (stiff_density_pos o))

theorem ratio_formula (o : Shot) (x : ℝ) (hg : 1 ≤ g) :
    ratio o x g = (modulus o + g*(x-o.d/2)) / (modulus o + g*o.d/2) := by
  have he : modulus o + g*o.d/2 = ref o g := by unfold modulus ref; ring
  rw [he,ratio,add_div' _ _ _ (ref_positive o hg).ne']
  unfold modulus ref
  ring

theorem ratio_positive (hx : 0 < x) (hg : g ∈ Icc 1 o.G) : 0 < ratio o x g := by
  have hh := (le_div_iff₀ o.mid_pos).mp hg.2
  have hp := zero_lt_one.trans_le hg.1
  rw [ratio_formula o x hg.1]
  apply div_pos _ (add_pos (modulus_pos o) (half_pos (mul_pos hp o.rise)))
  unfold modulus
  linarith only [hh,mul_pos hp hx,mul_nonneg hp.le o.pressure]

theorem release_one (o : Shot) (x : ℝ) :
    release o x 1 = o.piston - sound o 1 * Real.log (ratio o x 1) := by
  simp [release,exponent,dslope_same,Real.deriv_exp]

theorem release_formula (hx : 0 < x) (hg : g ∈ Icc 1 o.G) (h : 1 < g) :
    release o x g =
      o.piston + 2*sound o g*(1-(ratio o x g)^exponent g)/(g-1) := by
  let t := Real.log (ratio o x g)
  have he : (t * exponent g) * dslope Real.exp 0 (t * exponent g) =
      Real.exp (t * exponent g) - 1 := by
    simpa only [sub_zero,smul_eq_mul,Real.exp_zero] using
      sub_smul_dslope Real.exp 0 (t * exponent g)
  rw [Real.rpow_def_of_pos (ratio_positive hx hg)]
  change o.piston - sound o g * (t/g) * dslope Real.exp 0 (t * exponent g) =
    o.piston + 2*sound o g*(1-Real.exp (t * exponent g))/(g-1)
  rw [show 1-Real.exp (t * exponent g) = -((t * exponent g) *
      dslope Real.exp 0 (t * exponent g)) by rw [he]; ring]
  have hp := sub_pos.mpr h
  have hq := zero_lt_one.trans h
  unfold exponent
  field_simp
  ring

theorem ref_post (ha : Fits o a) : ref o a.g.γ = (incident o a).post.A := by
  rw [post_modulus ha,mul_add,mul_one,mul_left_comm _ a.g.γ,width_eq,ref,modulus]
  ring

theorem ratio_post (ha : Fits o a) (x : ℝ) :
    ratio o x a.g.γ = 1 + (x-o.d)/(incident o a).post.P := by
  rw [ratio,ref_post ha,Fluid.A,show (incident o a).post.g = a.g from rfl,
    mul_div_mul_left _ _ (zero_lt_one.trans a.g.exponent).ne']

theorem trial_eq (ha : Fits o a) (hx : 0 < x) :
    trial o x a.g.γ = response o a x := by
  rw [trial,response,show (incident o a).v = o.piston from ha.v]
  split
  next h =>
    rw [Fluid.curve_compress _ (sub_nonneg.mpr h),Fluid.v,Fluid.Z,post_density ha,post_line ha,
      compress,impedanceSq,stiffDensity,div_mul_eq_mul_div]
  next h =>
    rw [Fluid.curve_expand _ (sub_nonpos.mpr (le_of_not_ge h)),Fluid.rarefy,
      release_formula hx (allowed_closed ha.allowed) a.g.exponent,
      sound,ref_post ha,ratio_post ha,Fluid.c,post_density ha,stiffDensity,Fluid.expansion,
      show (incident o a).post.g = a.g from rfl,exponent]
    ring

theorem margin_residual (ha : Fits o a) (L : Load) (hx : 0 < x) :
    margin o L x a.g.γ = -(incident o a).residual L x := by
  rw [margin,trial_eq ha hx,response,Incident.residual,show (incident o a).d = o.d from rfl]
  ring

theorem pressure_ge_iff (ha : Fits o a) (L : Load) (hx : 0 < x) :
    x ≤ (incident o a).star L ↔ 0 ≤ margin o L x a.g.γ := by
  rw [Incident.compare_low _ _ hx.le,margin_residual ha L hx,neg_nonneg]

theorem pressure_le_iff (ha : Fits o a) (L : Load) (hx : 0 < x) :
    (incident o a).star L ≤ x ↔ margin o L x a.g.γ ≤ 0 := by
  rw [Incident.compare_high _ _ hx.le,margin_residual ha L hx,neg_nonpos]

theorem pressure_eq_iff (ha : Fits o a) (L : Load) (hx : 0 < x) :
    (incident o a).star L = x ↔ margin o L x a.g.γ = 0 := by
  rw [le_antisymm_iff,pressure_le_iff ha L hx,pressure_ge_iff ha L hx,le_antisymm_iff]

theorem nonpositive_level (o : Shot) (L : Load) (a : Fluid) (hx : x ≤ 0) :
    x < (incident o a).star L := hx.trans_lt (Incident.star_pos _ _)

theorem pressure_branch (ha : Fits o a) (L : Load) :
    (o.d ≤ (incident o a).star L ↔ o.Z^2 ≤ L.C + L.B*o.d) ∧
    ((incident o a).star L ≤ o.d ↔ L.C + L.B*o.d ≤ o.Z^2) := by
  rw [←L.Z_sq o.rise.le,sq_le_sq₀ o.Z_pos.le (L.Z_pos o.rise.le).le,
    sq_le_sq₀ (L.Z_pos o.rise.le).le o.Z_pos.le,←ha.Z]
  exact ⟨(incident o a).reflect L,(incident o a).release L⟩

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.allowed_closed
#print axioms Kasumi.Impact.Gauge.allowed_between
#print axioms Kasumi.Impact.Gauge.impedance_positive
#print axioms Kasumi.Impact.Gauge.ref_positive
#print axioms Kasumi.Impact.Gauge.sound_positive
#print axioms Kasumi.Impact.Gauge.ratio_formula
#print axioms Kasumi.Impact.Gauge.ratio_positive
#print axioms Kasumi.Impact.Gauge.release_one
#print axioms Kasumi.Impact.Gauge.release_formula
#print axioms Kasumi.Impact.Gauge.ref_post
#print axioms Kasumi.Impact.Gauge.ratio_post
#print axioms Kasumi.Impact.Gauge.trial_eq
#print axioms Kasumi.Impact.Gauge.margin_residual
#print axioms Kasumi.Impact.Gauge.pressure_ge_iff
#print axioms Kasumi.Impact.Gauge.pressure_le_iff
#print axioms Kasumi.Impact.Gauge.pressure_eq_iff
#print axioms Kasumi.Impact.Gauge.nonpositive_level
#print axioms Kasumi.Impact.Gauge.pressure_branch
