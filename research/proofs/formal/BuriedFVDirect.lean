import BuriedFVOptimality

/-! Interface for arbitrary pressure-based shock intervals, including moment reconstruction. -/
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

variable (b : ℝ → ℝ) (y : ℝ) (T : Train a)

def assemble (a : Range) (N : ℕ) (H : List ℝ) (S G E : ℝ) : Components where
  compression := G-S-N*(16*H.sum)
  shock := S
  friction := N*(16*H.sum)
  space := N*E-G
  time := N*(changeU a implicitStep H-E)
  iterate := N*iterError a H

def direct (n : ℕ) (a : Range) (N : ℕ) (H : List ℝ) (S G : ℝ) :=
  assemble a N H S G (center n a H)

theorem exact_direct (w : Schedule a H) :
    exactTerms D α L hL b y T H = assemble a T.points.length H
      (readShock D b y α L hL T H.sum) (gross T H.sum) (changeExact a H.sum) := by
  have hw := train_budget D α L hL b y T (allowed_time w)
  have hd := drag_sum D b y α T _ (allowed_time w)
  simp only [exactTerms,assemble,hd,timeError,trainSpace]
  congr 1
  linarith only [hw,hd]

theorem direct_closure (n : ℕ) (a : Range) (N : ℕ) (H : List ℝ) (S G : ℝ) :
    closeSum (direct n a N H S G) = N*changeU a predictor H := by
  simp only [closeSum,direct,assemble,iterError]
  ring

theorem direct_bound (n : ℕ) (w : Schedule a H) {S G εS εG : ℝ}
    (hs : |readShock D b y α L hL T H.sum-S| ≤ εS) (hg : |gross T H.sum-G| ≤ εG) :
    Enclosure (exactTerms D α L hL b y T H) (direct n a T.points.length H S G)
      1 0 εS εG (T.points.length*spreadE n a H) := by
  rw [exact_direct D α L hL b y T w]
  apply coordinates
  intro c
  have he := worst_bound (r:=0) c (show (0:ℝ) ≤ 1 by norm_num)
    (Nat.cast_nonneg T.points.length) hs hg (center_bound w n)
  apply le_trans _ he
  apply le_of_eq
  congr 1
  simp only [functional,direct,assemble,signedError,meanCoeff,baseCoeff,probeCoeff,solverCoeff]
  ring

theorem measured_bound (n : ℕ) (w : Schedule a H) {S εS : ℝ}
    (hs : |readShock D b y α L hL T H.sum-S| ≤ εS) :
    Enclosure (exactTerms D α L hL b y T H)
      (direct n a T.points.length H S
        ((∑ i, readEnergy D b y α L hL i T H.sum)-(∑ i, readEnergy D b y α L hL i T 0)))
      1 0 εS 0 (T.points.length*spreadE n a H) := by
  rw [train_increase]
  exact direct_bound D α L hL b y T n w hs (by simp)

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.exact_direct
#print axioms Kasumi.BuriedFV.direct_closure
#print axioms Kasumi.BuriedFV.direct_bound
#print axioms Kasumi.BuriedFV.measured_bound
