import InteractionMach

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}


open Real
variable (h : Admits a p) (D B z α r : ℝ) (hr : r^2=1)

def probe (t U : ℝ) := U/thin t - (Buried.middle h α).v t (r*core a p t)

theorem probe_value (t U : ℝ) : commonZ (t:=t) h (probe h α r t U) α r = U := by
  rw [commonZ,probe,sub_add_cancel,div_mul_cancel₀ _ (thin_pos t).ne']

theorem any_phase (t : ℝ) (i : I) {M : ℝ} (hm : 0 ≤ M) :
    ∃ B z : ℝ, speedMach (before (t:=t) h r B z α r i) = M := by
  refine ⟨-(s i*commonY a p t r),probe h α r t (√(M^2/factorIn p)),?_⟩
  have e := lab_formula h r (-(s i*commonY a p t r)) (probe h α r t (√(M^2/factorIn p))) α r i t
  rw [probe_value,sq_sqrt (div_nonneg (sq_nonneg M) (in_pos h).le)] at e
  simp only [neg_add_cancel,sub_self,zero_pow (by decide : 2≠0),zero_add,
    mul_div_cancel₀ _ (in_pos h).ne',labSq] at e
  exact (sq_eq_sq₀ (sqrt_nonneg _) hm).mp e

theorem sq_nonnegative (t : ℝ) (i : I) : 0 ≤ labSq h D B z α r t i := sq_nonneg _

theorem center_floor (t : ℝ) :
    factorIn p*((D-r)^2+B^2) ≤ labSq h D B z α r t 1 := by
  rw [lab_formula]
  simp only [s,Matrix.cons_val_one,Matrix.cons_val_zero,zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (in_pos h).le

theorem realize_squared (t : ℝ) (M : I → ℝ) :
    (∃ z : ℝ, ∀ i, labSq h D B z α r t i = M i) ↔
    M 0 + M 2 - 2*M 1 = 2*factorIn p*(commonY a p t r)^2 ∧
    M 0 - M 2 = 4*factorIn p*commonY a p t r*B ∧
    factorIn p*((D-r)^2+B^2) ≤ M 1 := by
  constructor
  · rintro ⟨z,hz⟩
    rw [←hz,←hz,←hz]
    exact ⟨curvature ..,asymmetry ..,center_floor ..⟩
  rintro ⟨h₁,h₂,h₃⟩
  let v := M 1/factorIn p - ((D-r)^2+B^2)
  have hv : 0 ≤ v := sub_nonneg.mpr ((le_div_iff₀ (in_pos h)).mpr
    ((mul_comm _ _).trans_le h₃))
  let z := probe h α r t (√v)
  have hmid : labSq h D B z α r t 1 = M 1 := by
    rw [lab_formula]
    simp only [s,Matrix.cons_val_one,Matrix.cons_val_zero,zero_mul,add_zero,z,probe_value,sq_sqrt hv,v,add_sub_cancel]
    rw [mul_div_cancel₀ _ (in_pos h).ne']
  refine ⟨z,?_⟩
  intro i
  have hu := curvature h D B z α r t
  have ha := asymmetry h D B z α r t
  fin_cases i
  · change labSq _ _ _ _ _ _ _ 0 = M 0
    linarith only [hu,ha,hmid,h₁,h₂]
  · exact hmid
  change labSq _ _ _ _ _ _ _ 2 = M 2
  linarith only [hu,ha,hmid,h₁,h₂]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.probe_value
#print axioms Kasumi.Interaction.any_phase
#print axioms Kasumi.Interaction.sq_nonnegative
#print axioms Kasumi.Interaction.center_floor
#print axioms Kasumi.Interaction.realize_squared
