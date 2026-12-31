import ImpactDiffuseFrontEnergy

/-!
Tangential thermal stratification at constant pressure. A single closed region covers the
actual traces for every Mach number in this material. Every mixed point lies strictly outside
it.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Real
open Rail.Stability (encode)
variable (D : Regime)

def upstream (y : ℝ) := 1/32 + (32 + exp y)⁻¹
def temp (j : Bool) (y : ℝ) := D.scale*(upstream y + if j then 1/8 else 0)
def ent (j : Bool) (y : ℝ) := log (temp D j y)
def stretchX (j : Bool) : ℝ := if j then D.r⁻¹ else 1
def station (j : Bool) (y : ℝ) := Envelope.pair (stretchX D j) (ent D j y)
def hiddenState (y : ℝ) := Envelope.pair D.r⁻¹ (ent D false y)
def occupied : Set Plane :=
  {p | 2*D.k*(1-p 0)^3 ≤ D.B*exp (p 1)*(p 0)^2}

variable (j : Bool) (y : ℝ)

theorem bounds : 1/32 < upstream y ∧ upstream y < 1/16 := by
  have h : (32 + exp y)⁻¹ < (32 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (by positivity) (by norm_num)).mpr (lt_add_of_pos_right _ (exp_pos y))
  exact ⟨lt_add_of_pos_right _ (by positivity),by unfold upstream; linarith only [h]⟩

theorem decreasing : StrictAnti upstream := by
  intro y z h
  unfold upstream
  apply add_lt_add_left
  exact (inv_lt_inv₀ (by positivity : 0 < 32 + exp z) (by positivity)).mpr
    (add_lt_add_left (exp_lt_exp.mpr h) _)

theorem regular_temp : ContDiff ℝ 1 (temp D j) :=
  contDiff_const.mul ((contDiff_const.add ((contDiff_const.add contDiff_id.exp).inv
    (fun y => by change 32 + exp y ≠ 0; positivity))).add contDiff_const)

theorem temp_pos : 0 < temp D j y := by
  apply mul_pos D.scale_pos
  cases j <;> norm_num <;> linarith only [(bounds y).1]

theorem exp_ent : exp (ent D j y) = temp D j y := exp_log (temp_pos D j y)

theorem warming : ent D false y < ent D true y := by
  apply log_lt_log (temp_pos D false y)
  exact mul_lt_mul_of_pos_left (by norm_num) D.scale_pos

theorem ent_anti : StrictAnti (ent D false) := by
  intro y z h
  exact log_lt_log (temp_pos D false z)
    (mul_lt_mul_of_pos_left (add_lt_add_right (decreasing h) _) D.scale_pos)

theorem ent_smooth : ContDiff ℝ 1 (ent D j) :=
  (regular_temp D j).log fun z => (temp_pos D j z).ne'

theorem hidden_continuous : Continuous (hiddenState D) := by
  have h : hiddenState D = (encode 1) ∘ fun z => (D.r⁻¹,ent D false z) := by
    funext z
    simp [hiddenState,encode]
  rw [h]
  exact (Rail.Stability.smooth_encode 1).continuous.comp
    (continuous_const.prodMk (ent_smooth D false).continuous)

theorem hidden_injective : Function.Injective (hiddenState D) := by
  intro y z h
  exact (ent_anti D).injective (congrArg (fun p : Plane => p 1) h)

theorem occupied_closed : IsClosed (occupied D) := by
  have hc (i : Fin 2) : Continuous (fun p : Plane => p i) :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).continuous
  exact isClosed_le (continuous_const.mul ((continuous_const.sub (hc 0)).pow 3))
    ((continuous_const.mul (continuous_exp.comp (hc 1))).mul ((hc 0).pow 2))

theorem mixed_threshold :
    2*D.k*(1-D.r⁻¹)^3 = D.B*(D.scale*(1/8))*(D.r⁻¹)^2 := by
  rw [D.scaled,Regime.gain]
  have hr := D.r_pos.ne'
  field_simp
  left
  ring

theorem trace_in : station D j y ∈ occupied D := by
  cases j
  · change 2*D.k*(1-1)^3 ≤ D.B*exp (ent D false y)*(1:ℝ)^2
    simp only [sub_self,zero_pow (by norm_num : 3 ≠ 0),mul_zero,one_pow,mul_one]
    exact (mul_pos D.B_pos (exp_pos _)).le
  change 2*D.k*(1-D.r⁻¹)^3 ≤ D.B*exp (ent D true y)*(D.r⁻¹)^2
  rw [mixed_threshold,exp_ent]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ D.B_pos.le
  apply mul_le_mul_of_nonneg_left _ D.scale_pos.le
  norm_num
  linarith only [(bounds y).1]

theorem unseen : hiddenState D y ∈ Observation.hidden positive (occupied D) := by
  rw [Observation.hidden,(occupied_closed D).closure_eq]
  refine ⟨inv_pos.mpr D.r_pos,?_⟩
  change ¬ 2*D.k*(1-D.r⁻¹)^3 ≤ D.B*exp (ent D false y)*(D.r⁻¹)^2
  rw [mixed_threshold,exp_ent]
  apply not_le.mpr
  apply mul_lt_mul_of_pos_right _ (sq_pos_of_pos (inv_pos.mpr D.r_pos))
  apply mul_lt_mul_of_pos_left _ D.B_pos
  apply mul_lt_mul_of_pos_left _ D.scale_pos
  norm_num
  linarith only [(bounds y).2]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.bounds
#print axioms Kasumi.Impact.Atlas.DiffuseFront.decreasing
#print axioms Kasumi.Impact.Atlas.DiffuseFront.regular_temp
#print axioms Kasumi.Impact.Atlas.DiffuseFront.temp_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.exp_ent
#print axioms Kasumi.Impact.Atlas.DiffuseFront.warming
#print axioms Kasumi.Impact.Atlas.DiffuseFront.ent_anti
#print axioms Kasumi.Impact.Atlas.DiffuseFront.ent_smooth
#print axioms Kasumi.Impact.Atlas.DiffuseFront.hidden_continuous
#print axioms Kasumi.Impact.Atlas.DiffuseFront.hidden_injective
#print axioms Kasumi.Impact.Atlas.DiffuseFront.occupied_closed
#print axioms Kasumi.Impact.Atlas.DiffuseFront.mixed_threshold
#print axioms Kasumi.Impact.Atlas.DiffuseFront.trace_in
#print axioms Kasumi.Impact.Atlas.DiffuseFront.unseen
