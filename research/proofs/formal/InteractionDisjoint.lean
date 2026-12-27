import InteractionCornerScan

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

/-! The projections may have holes even for a single pressure. This
prevents replacing full feasibility by a test against its interval hull. -/
def exampleRange : Range := ⟨2,4,by norm_num,by norm_num⟩
def instant0 : Instant exampleRange := ⟨0,le_rfl,(window_pos _).le⟩
def examplePair : Channels := (9/196,1/35)
def exampleSet := supported instant0 1 examplePair (19/490)

theorem disconnected_example :
    (∃ v ∈ exampleSet, together v=1/28) ∧ (∃ v ∈ exampleSet, together v=3/28) ∧
    ¬ (∃ v ∈ exampleSet, together v=2/28) := by
  have h₂ : Admits exampleRange 2 := by norm_num [Admits,exampleRange]
  have h₄ : Admits exampleRange 4 := by norm_num [Admits,exampleRange]
  have he (p : ℝ) (h : Admits exampleRange p) :
      homogeneous exampleRange 1 instant0 p ∈ imagePairs instant0 1 := by
    refine (train_image instant0 1).mpr ⟨_,BuriedFV.copies 1 h,?_⟩
    rw [expected,BuriedFV.copied_sum,BuriedFV.copied_sum,homogeneous]
  refine ⟨⟨_,⟨he 2 h₂,?_⟩,?_⟩,⟨_,⟨he 4 h₄,?_⟩,?_⟩,?_⟩
  · norm_num [examplePair,homogeneous,gap₁,abs_div,instant0,lag,rate,partner,window,speed,exampleRange]
  · norm_num [together,homogeneous,instant0,lag,rate,partner,window,speed,exampleRange]
  · norm_num [examplePair,homogeneous,gap₁,abs_div,instant0,lag,rate,partner,window,speed,exampleRange]
  · norm_num [together,homogeneous,instant0,lag,rate,partner,window,speed,exampleRange]
  rintro ⟨v,hv,ht⟩
  obtain ⟨T,hT,rfl⟩ := (train_image instant0 1).mp hv.1
  obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp hT
  have hh := hv.2
  change gap₁ examplePair (expected T instant0) ≤ 19/490 at hh
  rw [train_sum instant0 T hT,hq] at ht
  norm_num [Buried.powers,Buried.testSum,lag,instant0,window,speed,exampleRange] at ht
  have heq : q=3 := by linarith only [ht]
  rw [expected,hq,heq] at hh
  norm_num [Buried.testSum,gap₁,abs_div,examplePair,instant0,lag,rate,partner,window,speed,exampleRange] at hh

end Kasumi.Interaction
#print axioms Kasumi.Interaction.disconnected_example
