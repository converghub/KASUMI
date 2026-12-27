import InteractionEntropy
import InteractionMix
import BuriedWeakFirstLaw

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


open MeasureTheory
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ)
variable (i : I) (φ : Test4) (B : Rect)

def dragMass (t : ℝ) (w : Fan.Field) (x : ℝ) :=
  let q := value P.D P.B 0 w t x
  PhaseDrag.heat (EulerRay.vel q) (autonomous q) i
def workMass (t : ℝ) (w : Fan.Field) (x : ℝ) :=
  -(j i*pressure w t-P.L i)*(w.base.ux t x+thin t)
def dragKernel (t X : ℝ) (w : Fan.Field) (x : ℝ) :=
  dragMass P i t w x*sectionWeight φ B t X
def workKernel (t X : ℝ) (w : Fan.Field) (x : ℝ) :=
  workMass P i t w x*sectionWeight φ B t X

def bulkDrag (t₀ t₁ : ℝ) := spacetime P T ξ (dragKernel P i φ B) t₀ t₁
def bulkWork (t₀ t₁ : ℝ) := spacetime P T ξ (workKernel P i φ B) t₀ t₁

theorem drag_density (z : ℝ) :
    dragMass P i t w x = PhaseDrag.heat (EulerRay.vel (value P.D P.B z w t x))
      (autonomous (value P.D P.B z w t x)) i := by
  simp [dragMass,PhaseDrag.heat,autonomous,PhaseDrag.dist2,EulerRay.vel,value,state,Fin.sum_univ_three]

theorem bulk_density (z : ℝ) :
    rhs (g P.L P.hL) (value P.D P.B z w t x) (w.base.ux t x+thin t) i .internal =
      dragMass P i t w x + workMass P i t w x := by
  rw [drag_density P i z]
  simp only [rhs,value,conduction,sub_zero,FrontHeat.p,g,state,workMass,neg_mul,sub_eq_add_neg,neg_zero,add_zero]

theorem regular_split :
    forcing P i .internal φ B =
      fun t X w x => dragKernel P i φ B t X w x + workKernel P i φ B t X w x := by
  funext t X w x
  unfold forcing forcing4 dragKernel workKernel sectionWeight
  simp only [bulk_density,across_mul]
  rw [add_mul]

theorem drag_regular : SmoothKernel (dragKernel P i φ B) := by
  intro w hw
  have hq (i : I) : Varies (fun y : (ℝ × ℝ) × ℝ => value P.D P.B 0 w y.1.1 y.2 i) :=
    gas_cont P hw continuous_fst.fst continuous_snd continuous_const i
  exact (heat_cont hq i).mul ((sectionWeight_cont φ B).comp continuous_fst)

theorem work_regular : SmoothKernel (workKernel P i φ B) := by
  intro w hw
  have h : Continuous fun q : (ℝ × ℝ) × ℝ => thin q.1.1 := continuous_thin.comp continuous_fst.fst
  exact ((((continuous_const.mul (continuous_const.mul h)).sub continuous_const).neg).mul
    ((hw.base.grad.comp (continuous_fst.fst.prodMk continuous_snd)).add h)).mul
      ((sectionWeight_cont φ B).comp continuous_fst)

theorem drag_positive {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hp : PositiveOn P T ξ φ B t₀ t₁) : 0 ≤ bulkDrag P T ξ i φ B t₀ t₁ := by
  apply intervalIntegral.integral_nonneg ht
  intro t h
  apply intervalIntegral.integral_nonneg (width_nonnegative P T ξ t)
  intro X hX
  apply mul_nonneg
  · exact PhaseDrag.nonnegative _ (auto_law _) i
  exact across_nonneg B fun y hy z hz => hp t h X (y,z) ⟨hX,hy,hz⟩

variable {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
include ht hj

theorem weak_first_law :
    transported4 P T ξ i .internal φ B t₀ t₁ + stock P T ξ i .internal φ B t₀ +
      (bulkWork P T ξ i φ B t₀ t₁ + singular P φ B T ξ t₀ t₁ (reversible P.L i)) +
      singular P φ B T ξ t₀ t₁ (irreversible i) + bulkDrag P T ξ i φ B t₀ t₁ =
    stock P T ξ i .internal φ B t₁ + throughEnds P i .internal φ B T ξ t₀ t₁ +
      sides P T ξ i .internal φ B t₀ t₁ := by
  have h := weak_internal P T ξ i φ B ht hj
  rw [separate_sources P T ξ i .internal φ B ht hj,fromBulk,regular_split,
    spacetime_add P T ξ ht hj (drag_regular P i φ B) (work_regular P i φ B)] at h
  unfold bulkWork bulkDrag
  linear_combination h

end Kasumi.Interaction
#print axioms Kasumi.Interaction.drag_density
#print axioms Kasumi.Interaction.bulk_density
#print axioms Kasumi.Interaction.regular_split
#print axioms Kasumi.Interaction.drag_regular
#print axioms Kasumi.Interaction.work_regular
#print axioms Kasumi.Interaction.drag_positive
#print axioms Kasumi.Interaction.weak_first_law
