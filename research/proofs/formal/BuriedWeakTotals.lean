import BuriedWeakMinimax
import BuriedHistory

/-! Transition from one phase on one shock sheet to all three phases and both sheets per tile. The work total includes smooth expansion work. -/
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

variable (P : Setup) (i : I) (t : ℝ) {n : ℕ}

def multiplier := 8*t/j i
def asHeat (H : Fin n → ℝ) := multiplier i t * ∑ k, H k
def asWork (W : Fin n → ℝ) := multiplier i t * ∑ k, (W k-j i+P.L i)
def asDrag (n : ℕ) (t : ℝ) := n*(16*t)
def trueHeat (p : Fin n → ℝ) := 4*t * ∑ k, rate (p k)
def trueWork (p : Fin n → ℝ) := 4*t * ∑ k, (p k-1-rate (p k))

theorem multiplier_nonneg (ht : 0 ≤ t) : 0 ≤ multiplier i t :=
  div_nonneg (mul_nonneg (by norm_num) ht) (SlipShock.j_pos i).le

theorem scale_heat (p : Fin n → ℝ) :
    asHeat i t (fun k => irreversible i (p k)) = trueHeat t p := by
  have hj := SlipShock.j_pos i
  rw [asHeat,trueHeat,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold multiplier irreversible
  field_simp
  ring

theorem scale_work (p : Fin n → ℝ) :
    asWork P i t (fun k => reversible P.L i (p k)) = trueWork t p := by
  have hj := SlipShock.j_pos i
  rw [asWork,trueWork,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold multiplier reversible irreversible
  field_simp
  ring

variable {t} {p : Fin n → ℝ} {T : Train a} (h : T.points = List.ofFn p)
    (ht : t ∈ times a) (z : ℝ)
include h ht

theorem physical_heat :
    readShock P.D P.b z P.α P.L P.hL T t = trueHeat t p := by
  rw [shock_sum _ _ _ _ _ _ _ _ ht,h,testSum,List.map_ofFn,List.sum_ofFn]
  rfl

theorem physical_work :
    readWork P.D P.b z P.α P.L P.hL T t = trueWork t p := by
  rw [work_sum _ _ _ _ _ _ _ _ ht,h,testSum,testSum,List.map_ofFn,List.map_ofFn,
    List.sum_ofFn,List.sum_ofFn,trueWork,←Finset.sum_sub_distrib]
  simp only [Function.comp_apply,one_mul,sub_eq_add_neg]

theorem physical_drag :
    readDrag P.D P.b z P.α T t = asDrag n t := by
  rw [drag_sum _ _ _ _ _ _ ht,h,List.length_ofFn]
  rfl

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.multiplier_nonneg
#print axioms Kasumi.BuriedWeak.scale_heat
#print axioms Kasumi.BuriedWeak.scale_work
#print axioms Kasumi.BuriedWeak.physical_heat
#print axioms Kasumi.BuriedWeak.physical_work
#print axioms Kasumi.BuriedWeak.physical_drag
