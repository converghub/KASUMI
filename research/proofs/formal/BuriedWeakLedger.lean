import BuriedWeakMixture

/-! The unit-test identity supplies the physical change of stock. E, M, U are supplied comparison values. Their interpretation as numerical stages needs separate justification. -/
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

variable (i : I) (B : Rect) (t₀ t₁ : ℝ)

def increase (t : ℝ) := totalStock P T ξ B t-totalStock P T ξ B 0
def comparisonGap (E t : ℝ) := E-increase P T ξ B t

theorem area_nonnegative : 0 ≤ area B :=
  mul_nonneg (sub_nonneg.mpr B.hy) (sub_nonneg.mpr B.hz)

theorem area_positive (h : OpenRect B) : 0 < area B :=
  mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)

variable (ht : t ∈ times a) (hc : Continuous P.b)
include ht hc
theorem phase_budget :
    stock P T ξ i .internal oneTest B t-stock P T ξ i .internal oneTest B 0 =
    bulkWork P T ξ i oneTest B 0 t + singular P oneTest B T ξ 0 t (reversible P.L i) +
    singular P oneTest B T ξ 0 t (irreversible i) + bulkDrag P T ξ i oneTest B 0 t := by
  have h := weak_first_law T ξ i oneTest B hc ht.1 (includes ht)
  rw [constant_transport P T ξ _ B _ _ _ hc,constant_end,constant_sides] at h
  linarith

theorem mixture_budget :
    increase P T ξ B t = totalRev P T ξ B 0 t + totalShock P T ξ B 0 t +
      totalDrag P T ξ B 0 t := by
  unfold increase totalStock totalRev totalShock totalDrag
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => phase_budget P T ξ i B ht hc

theorem comparison_budget (E M U : ℝ) :
    U - totalRev P T ξ B 0 t =
      totalShock P T ξ B 0 t + totalDrag P T ξ B 0 t +
      comparisonGap P T ξ B E t + (M-E) + (U-M) := by
  rw [comparisonGap,mixture_budget P T ξ B ht hc]
  ring

theorem total_values {n : ℕ} {p : Fin n → ℝ} (hT : T.points=List.ofFn p) :
    totalShock P T ξ B 0 t = area B*trueHeat t p ∧
    totalRev P T ξ B 0 t = area B*trueWork t p ∧
    totalDrag P T ξ B 0 t = area B*asDrag n t ∧
    increase P T ξ B t = area B*(combined t p+asDrag n t) := by
  rw [mixture_budget P T ξ B ht hc,record_heat P T ξ B ht 0,record_work P T ξ B ht 0,
    record_drag P T ξ B ht 0,physical_heat P hT ht,physical_work P hT ht,
    physical_drag P hT ht]
  exact ⟨rfl,rfl,rfl,by unfold combined; ring⟩

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.area_nonnegative
#print axioms Kasumi.BuriedWeak.area_positive
#print axioms Kasumi.BuriedWeak.phase_budget
#print axioms Kasumi.BuriedWeak.mixture_budget
#print axioms Kasumi.BuriedWeak.comparison_budget
#print axioms Kasumi.BuriedWeak.total_values
