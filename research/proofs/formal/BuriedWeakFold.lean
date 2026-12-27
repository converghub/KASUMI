import BuriedWeakAxesCont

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

variable (P : Setup) (T : Train a) (ξ : ℝ) (h : Admits a p) (c r : ℝ)

abbrev Block := ℝ → ℝ → Wall → Wall → Buried.Field → ℝ

def foldHalf (S : Block) :=
  S c r (fixed 0) (shock a p) (middle h P.α) +
  S c r (shock a p) (contact a p) (inlet h P.α r) +
  S c r (contact a p) movingEdge (buffer a P.α r) +
  S c r movingEdge (fixed 2) (ambient r)

def foldPair (S : Block) :=
  foldHalf P h c 1 S + foldHalf P h c (-1) S

def foldTrain (S : Block) :=
  ∑ k : Index T, foldPair P (ok T k) (site ξ k.val) S

def slice (P : Setup) (i : I) (m : Kind) (φ : Test4) (t₀ t₁ : ℝ) (u : Cross) : Block :=
  fun c r l b w => strip P.D c r (restrict φ u) t₀ t₁ l b (flow P.D P.b u.2 P.L P.hL i m w)

theorem slice_train (i : I) (m : Kind) (φ : Test4) (t₀ t₁ : ℝ) (u : Cross) :
    foldTrain P T ξ (slice P i m φ t₀ t₁ u) =
      trainVolume P u.2 i m (restrict φ u) T ξ t₀ t₁ := rfl

variable (B : Rect) (F : Cross → Block)

def foldContinuous (F : Cross → Block) : Prop :=
  ∀ c r l b, ∀ {w : Buried.Field}, Global w → Continuous (fun q => F q c r l b w)

def integrateBlock (B : Rect) (F : Cross → Block) : Block :=
  fun c r l b w => BuriedWeak.across B (fun u => F u c r l b w)

variable (hc : foldContinuous F)
include hc

theorem continuousHalf : Continuous fun q => foldHalf P h c r (F q) :=
  (((hc _ _ _ _ (global_middle h P.α)).add (hc _ _ _ _ (global_inlet h P.α r))).add
    (hc _ _ _ _ (global_buffer a P.α r))).add (hc _ _ _ _ (global_ambient r))

theorem continuousPair : Continuous fun q => foldPair P h c (F q) :=
  (continuousHalf P h c 1 F hc).add (continuousHalf P h c (-1) F hc)

theorem continuousTrain : Continuous fun q => foldTrain P T ξ (F q) :=
  continuous_finset_sum _ fun k _ => continuousPair P (ok T k) (site ξ k.val) F hc

theorem averageHalf :
    BuriedWeak.across B (fun q => foldHalf P h c r (F q)) =
      foldHalf P h c r (integrateBlock B F) := by
  have h₁ := hc c r (fixed 0) (shock a p) (global_middle h P.α)
  have h₂ := hc c r (shock a p) (contact a p) (global_inlet h P.α r)
  have h₃ := hc c r (contact a p) movingEdge (global_buffer a P.α r)
  have h₄ := hc c r movingEdge (fixed 2) (global_ambient r)
  rw [foldHalf]
  simp only [foldHalf]
  rw [across_add B ((h₁.add h₂).add h₃) h₄,across_add B (h₁.add h₂) h₃,across_add B h₁ h₂]
  rfl

theorem averagePair :
    BuriedWeak.across B (fun q => foldPair P h c (F q)) =
      foldPair P h c (integrateBlock B F) := by
  simp only [foldPair,across_add B (continuousHalf P h c 1 F hc)
    (continuousHalf P h c (-1) F hc),averageHalf P h c _ B F hc]

theorem averageTrain :
    BuriedWeak.across B (fun q => foldTrain P T ξ (F q)) =
      foldTrain P T ξ (integrateBlock B F) := by
  unfold foldTrain
  rw [across_sum B Finset.univ
    (f:=fun k : Index T => fun q => foldPair P (ok T k) (site ξ k.val) (F q))
    (fun k _ => continuousPair P (ok T k) _ F hc)]
  exact Finset.sum_congr rfl fun k _ => averagePair P (ok T k) _ B F hc

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.slice_train
#print axioms Kasumi.BuriedWeak.continuousHalf
#print axioms Kasumi.BuriedWeak.continuousPair
#print axioms Kasumi.BuriedWeak.continuousTrain
#print axioms Kasumi.BuriedWeak.averageHalf
#print axioms Kasumi.BuriedWeak.averagePair
#print axioms Kasumi.BuriedWeak.averageTrain
