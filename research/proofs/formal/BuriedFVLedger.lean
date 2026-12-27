import BuriedFVOptimal
import BuriedFVAsymptotic
import BuriedBudget

/-! The signed five-term ledger with a separate projection and closure defect. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

variable (b : ℝ → ℝ) (y : ℝ) (u : Admits a p)

def spaceError (a : Range) (p : ℝ) (H : List ℝ) :=
  changeExact a H.sum - actual p H.sum
def projectionError (a : Range) (p t : ℝ) := changeProjected a t - actual p t
def closureError (a : Range) (t : ℝ) := changeExact a t - changeProjected a t
def totalError (a : Range) (p : ℝ) (H : List ℝ) :=
  changeU a predictor H - actual p H.sum

theorem real_increase (t : ℝ) :
    (∑ i, energyStore u D b y α L hL i t)-(∑ i, energyStore u D b y α L hL i 0) =
      actual p t := by
  rw [mixture_store,mixture_store]
  unfold lag actual
  ring

theorem exact_space (H : List ℝ) :
    spatialDefect u D b y α L hL (changeExact a H.sum) H.sum = spaceError a p H := by
  rw [spatialDefect,real_increase]
  rfl

theorem split_space (a : Range) (p : ℝ) (H : List ℝ) :
    spaceError a p H = projectionError a p H.sum + closureError a H.sum := by
  unfold spaceError projectionError closureError
  ring

theorem total_split (a : Range) (p : ℝ) (H : List ℝ) :
    totalError a p H = spaceError a p H + timeError a H + iterError a H := by
  unfold totalError spaceError timeError iterError
  ring

variable (w : Schedule a H)
include w in
theorem tile_ledger :
    changeU a predictor H - rev u D b y α L hL H.sum =
      shock u D b y α L hL H.sum + drag u D b y α H.sum +
      spaceError a p H + timeError a H + iterError a H := by
  rw [←exact_space D α L hL b y u]
  exact Buried.ledger u (allowed_time w) D b y α L hL _ _ _

structure ErrorOrder (a : Range) (p : ℝ) (H : List ℝ) : Prop where
  projection : projectionError a p H.sum < 0
  closure : closureError a H.sum < 0
  space : spaceError a p H < 0
  time : timeError a H < 0
  cancellation : 2*|timeError a H| < iterError a H
  iterate : 0 < iterError a H
  lower : spaceError a p H < totalError a p H
  upper : totalError a p H < -(769/833)*actual p H.sum

include u w
theorem error_signs (ht : 0 < H.sum) : ErrorOrder a p H := by
  have he := strict_heat w ht
  have hv := physical_gt u ht
  have hp : projectionError a p H.sum < 0 := by
    unfold projectionError
    linarith only [he.drag,hv,ht]
  have hc : closureError a H.sum < 0 := by
    unfold closureError
    linarith only [he.positive,he.time,he.iteration,he.forward,he.projection]
  obtain ⟨h1,h2,_⟩ := signs w ht
  refine ⟨hp,hc,by rw [split_space]; exact add_neg hp hc,h1,h2,?_,?_,?_⟩
  · exact lt_of_le_of_lt (mul_nonneg (by norm_num) (abs_nonneg _)) h2
  · rw [totalError,spaceError]
    exact sub_lt_sub_right he.iteration _
  rw [totalError]
  linarith only [fraction_ceiling w u ht]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.real_increase
#print axioms Kasumi.BuriedFV.exact_space
#print axioms Kasumi.BuriedFV.split_space
#print axioms Kasumi.BuriedFV.total_split
#print axioms Kasumi.BuriedFV.tile_ledger
#print axioms Kasumi.BuriedFV.error_signs
