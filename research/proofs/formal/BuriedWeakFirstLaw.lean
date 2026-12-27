import BuriedWeakSharp

/-! Smooth pressure work, reversible jump work, irreversible jump heating and bulk friction in a single tested internal-energy balance. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

variable (i : I) (m : Kind) (φ : Test4) (B : Rect)

def dragMass (t : ℝ) (w : Buried.Field) := j i*coeff (w.a t)*w.a t^2/2
def workMass (t : ℝ) (w : Buried.Field) (x : ℝ) := -(j i*w.p-P.L i)*w.ux t x
def sectionWeight (t X : ℝ) := BuriedWeak.across B (fun u => φ.val ((t,X),u))
def dragKernel (t X : ℝ) (w : Buried.Field) (_ : ℝ) := dragMass i t w * sectionWeight φ B t X
def workKernel (t X : ℝ) (w : Buried.Field) (x : ℝ) :=
  workMass P i t w x * sectionWeight φ B t X

def bulkDrag (t₀ t₁ : ℝ) := spacetime P T ξ (dragKernel i φ B) t₀ t₁
def bulkWork (t₀ t₁ : ℝ) := spacetime P T ξ (workKernel P i φ B) t₀ t₁

theorem drag_density (z : ℝ) :
    dragMass i t w = PhaseDrag.heat (EulerRay.vel (value P.D P.b z w t x))
      (link (value P.D P.b z w t x)) i := (heat_share ..).symm

theorem bulk_density (z : ℝ) :
    source (g P.L P.hL) (value P.D P.b z w t x) (w.ux t x) i .internal =
      dragMass i t w + workMass P i t w x := by
  simp only [source,value,conduction,sub_zero,heat_share,FrontHeat.p,g,state,
    dragMass,workMass,neg_mul,sub_eq_add_neg,neg_zero,add_zero]

theorem regular_split :
    forcing P i .internal φ B =
      fun t X w x => dragKernel i φ B t X w x + workKernel P i φ B t X w x := by
  funext t X w x
  unfold forcing forcing4 dragKernel workKernel sectionWeight
  simp only [bulk_density,across_mul]
  rw [add_mul]

theorem sectionWeight_cont : Continuous (Function.uncurry (sectionWeight φ B)) :=
  across_cont B (f:=fun p u => φ.val (p,u)) (test_cont φ)

theorem drag_regular : SmoothKernel (dragKernel i φ B) := by
  intro w hw
  have h : Continuous fun t => dragMass i t w :=
    ((continuous_const.mul (continuous_coeff.comp hw.slip)).mul (hw.slip.pow 2)).div_const _
  exact (h.comp continuous_fst.fst).mul ((sectionWeight_cont φ B).comp continuous_fst)

theorem work_regular : SmoothKernel (workKernel P i φ B) := by
  intro w hw
  exact (continuous_const.mul (hw.grad.comp (continuous_fst.fst.prodMk continuous_snd))).mul
    ((sectionWeight_cont φ B).comp continuous_fst)

theorem drag_positive {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hp : PositiveOn P T ξ φ B t₀ t₁) : 0 ≤ bulkDrag P T ξ i φ B t₀ t₁ := by
  apply intervalIntegral.integral_nonneg ht
  intro t h
  apply intervalIntegral.integral_nonneg (width_nonnegative P T ξ t)
  intro X hX
  apply mul_nonneg
  · exact div_nonneg (mul_nonneg (mul_nonneg (SlipShock.j_pos i).le (coeff_pos _).le)
      (sq_nonneg _)) (by norm_num)
  exact across_nonneg B fun y hy z hz => hp t h X (y,z) ⟨hX,hy,hz⟩


variable {P} {t₀ t₁ : ℝ} (hc : Continuous P.b) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
include hc ht hj

theorem weak_first_law :
    transported4 P T ξ i .internal φ B t₀ t₁ + stock P T ξ i .internal φ B t₀ +
      (bulkWork P T ξ i φ B t₀ t₁ + singular P φ B T ξ t₀ t₁ (reversible P.L i)) +
      singular P φ B T ξ t₀ t₁ (irreversible i) + bulkDrag P T ξ i φ B t₀ t₁ =
    stock P T ξ i .internal φ B t₁ + throughEnds P i .internal φ B T ξ t₀ t₁ +
      sides P T ξ i .internal φ B t₀ t₁ := by
  have h := weak_internal T ξ i φ B hc ht hj
  rw [separate_sources T ξ i .internal φ B hc ht hj,fromBulk,regular_split,
    spacetime_add P T ξ ht hj (drag_regular i φ B) (work_regular P i φ B)] at h
  unfold bulkWork bulkDrag
  linear_combination h

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.drag_density
#print axioms Kasumi.BuriedWeak.bulk_density
#print axioms Kasumi.BuriedWeak.regular_split
#print axioms Kasumi.BuriedWeak.sectionWeight_cont
#print axioms Kasumi.BuriedWeak.drag_regular
#print axioms Kasumi.BuriedWeak.work_regular
#print axioms Kasumi.BuriedWeak.drag_positive
#print axioms Kasumi.BuriedWeak.weak_first_law
