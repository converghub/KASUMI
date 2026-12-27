import InteractionBlindOne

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


/-! Two pressures can defeat every uncalibrated noiseless experiment
of this type. The two records attain the conditional diameter. -/
def calibrationExample : Blind :=
  ⟨1,13/11,(13/245,22/245),0,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num [together]⟩

def mixedTrain : Buried.Train exampleRange := ⟨[2,4],by
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> norm_num [Admits,exampleRange]⟩

def twinTrain : Buried.Train exampleRange := ⟨[37/11,37/11],by
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hp
  rw [hp]
  norm_num [Admits,exampleRange]⟩

def twinSet := blindSet calibrationExample instant0 2

theorem mixed_match : expected mixedTrain instant0=calibrationExample.c := by
  norm_num [expected,mixedTrain,calibrationExample,Buried.testSum,instant0,lag,window,speed,
    exampleRange,partner,rate]

theorem twin_match :
    expected twinTrain instant0=rescale (13/11) calibrationExample.c := by
  norm_num [expected,twinTrain,calibrationExample,Buried.testSum,instant0,lag,window,speed,
    exampleRange,partner,rate,rescale]

theorem mixed_ok : expected mixedTrain instant0 ∈ twinSet := by
  apply (blind_equiv calibrationExample instant0 ((train_image instant0 2).mpr
    ⟨mixedTrain,rfl,rfl⟩)).mpr
  refine ⟨1,by norm_num [calibrationExample],?_⟩
  rw [mixed_match]
  norm_num [calibrationExample,gap₁,rescale]

theorem twin_ok : expected twinTrain instant0 ∈ twinSet := by
  apply (blind_equiv calibrationExample instant0 ((train_image instant0 2).mpr
    ⟨twinTrain,rfl,rfl⟩)).mpr
  refine ⟨13/11,by norm_num [calibrationExample],?_⟩
  rw [twin_match]
  norm_num [calibrationExample,gap₁]

theorem mixed_floor : minValue twinSet together = 1/7 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨_,mixed_ok,?_⟩,?_⟩
  · rw [mixed_match];norm_num [calibrationExample,together]
  rintro _ ⟨u,hu,rfl⟩
  exact le_trans (by norm_num [minD,calibrationExample,together] :
    1/7 ≤ minD calibrationExample) hu.2.1.1

theorem twin_ceiling : maxValue twinSet together = 13/77 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨_,twin_ok,?_⟩,?_⟩
  · rw [twin_match];norm_num [calibrationExample,together,rescale]
  rintro _ ⟨u,hu,rfl⟩
  exact hu.2.1.2.trans (by norm_num [maxD,calibrationExample,together])

def twinSteps : List ℝ := [1/112]

theorem twin_time : Schedule exampleRange 0 twinSteps := by
  constructor <;> norm_num [twinSteps,exampleRange,window,speed]

theorem twin_cost : blindError calibrationExample instant0 twinSteps 2=1/77 := by
  rw [error_eq calibrationExample instant0 ⟨_,mixed_ok⟩ (by decide),
    blindRadius,halfRange,rangeSize]
  change shockSlope exampleRange instant0 twinSteps.sum *
      ((maxValue twinSet together-minValue twinSet together)/2) = _
  rw [mixed_floor,twin_ceiling]
  norm_num [shockSlope,instant0,twinSteps,lag,exampleRange,window,speed]

theorem twin_minimax (P : FlowData) (ξ z : ℝ) (σ : Policy) (ha : P.α≠0) (K : ℝ) :
    (∃ Y : BuriedFV.Components, ∀ U : Buried.Train exampleRange, U.points.length=2 →
      couldRead calibrationExample instant0 P ξ U 0 0 →
      Certificate P ξ z (policyAdvance exampleRange σ) U twinSteps Y K) ↔ 1/77 ≤ K := by
  have h : twinSet.Nonempty := ⟨_,mixed_ok⟩
  rw [←twin_cost,error_eq calibrationExample instant0 h (by decide)]
  exact full_blind_minimax calibrationExample instant0 P ξ z _ twin_time ha
    (policy_positive P twin_time σ) le_rfl le_rfl (by norm_num [calibrationExample]) h

end Kasumi.Interaction
#print axioms Kasumi.Interaction.mixed_match
#print axioms Kasumi.Interaction.twin_match
#print axioms Kasumi.Interaction.mixed_ok
#print axioms Kasumi.Interaction.twin_ok
#print axioms Kasumi.Interaction.mixed_floor
#print axioms Kasumi.Interaction.twin_ceiling
#print axioms Kasumi.Interaction.twin_time
#print axioms Kasumi.Interaction.twin_cost
#print axioms Kasumi.Interaction.twin_minimax
