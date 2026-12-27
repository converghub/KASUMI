import InteractionAxesCont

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

variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (h : Admits a p) (c r : ℝ)

abbrev Block := ℝ → ℝ → Wall → Wall → Fan.Field → ℝ

def foldHalf (S : Block) :=
  S c r (BuriedWeak.fixed 0) (BuriedWeak.shock a p) (rear h P.α r) +
  S c r (BuriedWeak.shock a p) (contact a p) (fore h P.α r) +
  S c r (contact a p) movingEdge (mid a p P.α r) +
  S c r movingEdge (BuriedWeak.fixed 2) (outerLayer r)

def foldPair (S : Block) :=
  foldHalf P h c 1 S + foldHalf P h c (-1) S

def foldTrain (S : Block) :=
  ∑ k : Index T, foldPair P (ok T k) (site ξ k.val) S

def slice (P : FlowData) (i : I) (m : Kind) (φ : Test4) (t₀ t₁ : ℝ) (u : Cross) : Block :=
  fun c r l b w => strip P.D c r (restrict φ u) t₀ t₁ l b (current P.D P.B u.2 P.L P.hL i m w)

variable (B : Rect) (F : Cross → Block)

def foldContinuous (F : Cross → Block) : Prop :=
  ∀ c r l b, ∀ {w : Fan.Field}, ContinuousLayer w → Continuous (fun q => F q c r l b w)

def integrateBlock (B : Rect) (F : Cross → Block) : Block :=
  fun c r l b w => BuriedWeak.across B (fun u => F u c r l b w)

variable (hc : foldContinuous F)
include hc


theorem continuousHalf : Continuous fun q => foldHalf P h c r (F q) :=
  (((hc _ _ _ _ (rear_cont h P.α r)).add (hc _ _ _ _ (fore_cont h P.α r))).add
    (hc _ _ _ _ (mid_cont a p P.α r))).add (hc _ _ _ _ (far_cont r))

theorem continuousPair : Continuous fun q => foldPair P h c (F q) :=
  (continuousHalf P h c 1 F hc).add (continuousHalf P h c (-1) F hc)

theorem continuousTrain : Continuous fun q => foldTrain P T ξ (F q) :=
  continuous_finset_sum _ fun k _ => continuousPair P (ok T k) (site ξ k.val) F hc

theorem averageHalf :
    BuriedWeak.across B (fun q => foldHalf P h c r (F q)) =
      foldHalf P h c r (integrateBlock B F) := by
  have h₁ := hc c r (BuriedWeak.fixed 0) (BuriedWeak.shock a p) (rear_cont h P.α r)
  have h₂ := hc c r (BuriedWeak.shock a p) (contact a p) (fore_cont h P.α r)
  have h₃ := hc c r (contact a p) movingEdge (mid_cont a p P.α r)
  have h₄ := hc c r movingEdge (BuriedWeak.fixed 2) (far_cont r)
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

end Kasumi.Interaction
#print axioms Kasumi.Interaction.continuousHalf
#print axioms Kasumi.Interaction.continuousPair
#print axioms Kasumi.Interaction.continuousTrain
#print axioms Kasumi.Interaction.averageHalf
#print axioms Kasumi.Interaction.averagePair
#print axioms Kasumi.Interaction.averageTrain
