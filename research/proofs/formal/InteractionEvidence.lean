import InteractionBlindTwin
import FanLog

/-! Independent formal replay of the two JSON examples. Numerical
fields of each report are inserted as rational constants before Lean
checks the proof. The parameter choices are fixed in this file. -/
noncomputable section
namespace Kasumi.Interaction
open Set Fan
open SlipShock (I)
open Buried (Range guard speed window lag load thin Admits rate)
open BuriedFV (Components Within closeSum)
set_option maxHeartbeats 3000000

section Rounding
variable {a : Range}

theorem replay_bound {P : FlowData} {T : Buried.Train a} {ξ z : ℝ}
    {Φ : Advance} {H : List ℝ} {X Y : Components} {r δ : ℝ}
    (h : Certificate P ξ z Φ T H X r) (ht : 0 ≤ δ)
    (hc : closeSum Y = closeSum X) (hq : Y.shock=X.shock)
    (hx : Y.space=X.space) (hy : Y.time=X.time) (hj : Y.iterate=X.iterate)
    (hf : |X.friction-Y.friction| ≤ δ) :
    Certificate P ξ z Φ T H Y (r+δ) := by
  have hr : r ≤ r+δ := le_add_of_nonneg_right ht
  have h₀ : numerical Y=numerical X := by rw [numerical,numerical,hx,hy,hj]
  have hs : |observedError P Φ T ξ z H-numerical Y| ≤ r+δ :=
    h₀.symm ▸ h.signed.trans hr
  refine ⟨?_,hc.trans h.closed,h.time.trans hy.symm,h.iterate.trans hj.symm,hs,absolute_bounds hs⟩
  have hw : |X.compression-Y.compression| ≤ δ := by
    rw [closeSum,closeSum,hq,hx,hy,hj] at hc
    rw [show X.compression-Y.compression=-(X.friction-Y.friction) by linarith only [hc],abs_neg]
    exact hf
  refine ⟨(abs_sub_le _ X.compression _).trans (add_le_add h.all.work hw),?_,
    (abs_sub_le _ X.friction _).trans (add_le_add h.all.friction hf),?_,?_,?_⟩
  · rw [hq];exact h.all.shock.trans hr
  · rw [hx];exact h.all.space.trans hr
  · rw [hy];exact h.all.time.trans hr
  rw [hj];exact h.all.iterate.trans hr

theorem replay_policy (P : FlowData) (σ : Policy) (v : Channels)
    (T : Buried.Train a) (H : List ℝ) (s : Instant a) (hs : Schedule a 0 H) :
    baseline P (policyAdvance a σ) s H T.points.length v =
      estimate a P.α P.L σ H T.points.length s v := by
  have hh := baseline_eq P (policyAdvance a σ) s T 0 0 hs rfl (policy_positive P hs σ)
  rw [policy_bridge,policy_eq P T 0 0 hs,
    ←estimate_expected P.D P.B 0 P.α P.L P.hL T σ hs s.property.1] at hh
  have hi := congrArg Components.iterate hh
  simp only [baseline,estimate,complete,Fan.assemble] at hi ⊢
  rw [hi]

def checkFlow (D B : ℝ) : FlowData where
  D := D
  B := B
  α := 3/7
  L _ := 5/12
  hL _ := by norm_num

def checkClock := policyAdvance exampleRange (picardRule 1)
def twinCenter := rescale (12/11) calibrationExample.c

theorem twin_axes (v : Channels) (hv : v ∈ twinSet) :
    v ∈ Icc calibrationExample.c (rescale (13/11) calibrationExample.c) := by
  obtain ⟨hu,hz⟩ := blind_windows calibrationExample instant0 hv
  norm_num [calibrationExample,rescale] at hu hz ⊢
  exact ⟨⟨hu.1,hz.1⟩,hu.2,hz.2⟩

theorem twin_hint (f : Channels → ℝ) (hf : Monotone f) :
    midValue twinSet f = (f calibrationExample.c+f (rescale (13/11) calibrationExample.c))/2 := by
  have hl : IsLeast (f '' twinSet) (f calibrationExample.c) := by
    refine ⟨⟨_,mixed_ok,congrArg _ mixed_match⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hf (twin_axes v hv).1
  have hu : IsGreatest (f '' twinSet) (f (rescale (13/11) calibrationExample.c)) := by
    refine ⟨⟨_,twin_ok,congrArg _ twin_match⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hf (twin_axes v hv).2
  rw [midValue,minValue,maxValue,hl.csInf_eq,hu.csSup_eq]

theorem twin_coordinates : midChannels twinSet=twinCenter ∧ misalignment twinSet=0 := by
  have hh : midChannels twinSet=twinCenter := by
    rw [midChannels,twin_hint Prod.fst (fun _ _ h => h.1),twin_hint Prod.snd (fun _ _ h => h.2)]
    norm_num [twinCenter,rescale,calibrationExample]
  refine ⟨hh,?_⟩
  rw [misalignment,hh,midValue,mixed_floor,twin_ceiling]
  norm_num [twinCenter,rescale,calibrationExample,together]

variable (D B : ℝ)

theorem twin_target :
    blindEstimate calibrationExample instant0 (checkFlow D B) checkClock twinSteps 2 =
    estimate exampleRange (checkFlow D B).α (checkFlow D B).L (picardRule 1) twinSteps
      2 instant0 twinCenter := by
  change hullReport (checkFlow D B) _ instant0 twinSteps 2 twinSet=_
  rw [hullReport,twin_coordinates.1,twin_coordinates.2]
  simp only [compensate,mul_zero,sub_zero,add_zero]
  exact replay_policy (checkFlow D B) (picardRule 1) twinCenter mixedTrain twinSteps instant0 twin_time

end Rounding

section Numbers

theorem bound_runtime_log : Real.log (113/112) ∈ Icc
    (88889474172460258078502643401356700/10^37) (88889474172460258078502643401356701/10^37) := by
  have h := Real.abs_log_sub_add_sum_range_le (x:=-(1/112)) (by rw [abs_lt];norm_num) 19
  norm_num [Finset.sum_range_succ,abs_le,abs_of_nonneg (by norm_num : (0:ℝ)≤1/112)] at h
  constructor <;> linarith only [h.1,h.2]

variable (D B : ℝ)

theorem runtime_scale : multiplier exampleRange (checkFlow D B).α = 1236488/147 := by
  norm_num [multiplier,BuriedFV.density,initialMean,startMean,startGap,BuriedFV.cold,
    exampleRange,checkFlow,window,speed,load,Buried.guard,reserve,Fan.ceiling]

theorem step_trial :
    Fan.product (picardRule 1) meanScale 0 twinSteps=112/113 ∧
      Fan.product implicitRule meanScale 0 twinSteps=113/114 := by
  norm_num [twinSteps,Fan.product,picardRule,meanScale,attenuation,Fan.iterate,implicitRule,
    thin,max_def]

theorem check_shifts : (∑ i, (checkFlow D B).L i)=5/4 := by
  norm_num [checkFlow,SlipShock.I]

end Numbers

section SingleImage

def onePair (p : ℝ) := homogeneous exampleRange 1 instant0 p

theorem one_image {p : ℝ} (hp : Admits exampleRange p) :
    onePair p ∈ imagePairs instant0 1 := by
  refine (train_image _ _).mpr ⟨_,BuriedFV.copies 1 hp,?_⟩
  rw [expected,BuriedFV.copied_sum,BuriedFV.copied_sum,onePair,homogeneous]

theorem one_cost {p : ℝ} (hp : Admits exampleRange p) :
    onePair p ∈ exampleSet ↔ p=2 ∨ 17/5 ≤ p := by
  have h := image_order instant0 (one_image hp)
  have hl : 1/35 ≤ (onePair p).2 := by
    simpa only [show (lowPair exampleRange 1 instant0).2=(1/35:ℝ) by
      norm_num [lowPair,homogeneous,instant0,exampleRange,rate,partner,lag,window,speed]] using h.1.2
  have hh : (onePair p).1 ≤ 9/196 := by
    simpa only [show (highPair exampleRange 1 instant0).1=(9/196:ℝ) by
      norm_num [highPair,homogeneous,instant0,exampleRange,rate,lag,window,speed]] using h.2.1
  rw [exampleSet,supported,mem_inter_iff,and_iff_right (one_image hp),mem_setOf_eq,gap₁,examplePair]
  dsimp only
  rw [abs_of_nonneg (sub_nonneg.mpr hh),abs_of_nonpos (sub_nonpos.mpr hl)]
  have hp₂ : 2 ≤ p := hp.1
  have hk : 0 < p+3 := by linarith only [hp₂]
  rw [←sub_nonneg,←mul_le_mul_iff_of_pos_right hk,zero_mul]
  have id : (19/490-(9/196-(onePair p).1- (1/35-(onePair p).2)))*(p+3) =
      (p-2)*(5*p-17)/140 := by
    norm_num [onePair,homogeneous,instant0,exampleRange,rate,partner,lag,window,speed]
    field_simp
    ring
  rw [show 9/196-(onePair p).1+ -(1/35-(onePair p).2) =
    9/196-(onePair p).1-(1/35-(onePair p).2) from rfl,id,le_div_iff₀ (by norm_num),zero_mul]
  constructor
  · intro h₀
    rcases hp₂.eq_or_lt with hp'|hp'
    · exact Or.inl hp'.symm
    exact Or.inr (by linarith only [nonneg_of_mul_nonneg_right h₀ (sub_pos.mpr hp')])
  rintro (rfl|h₀)
  · norm_num
  exact mul_nonneg (sub_nonneg.mpr hp₂) (by linarith only [h₀])

theorem one_order (f : Channels → ℝ) (hf : Monotone f) :
    minValue exampleSet f=f (onePair 2) ∧ maxValue exampleSet f=f (onePair 4) := by
  have hlo : onePair 2 ∈ exampleSet :=
    (one_cost (by norm_num [Admits,exampleRange])).mpr (Or.inl rfl)
  have hhi : onePair 4 ∈ exampleSet :=
    (one_cost (by norm_num [Admits,exampleRange])).mpr (Or.inr (by norm_num))
  have hl : IsLeast (f '' exampleSet) (f (onePair 2)) := by
    refine ⟨⟨_,hlo,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hf (image_order instant0 hv.1).1
  have hu : IsGreatest (f '' exampleSet) (f (onePair 4)) := by
    refine ⟨⟨_,hhi,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hf (image_order instant0 hv.1).2
  exact ⟨hl.csInf_eq,hu.csSup_eq⟩

theorem one_coordinates :
    midChannels exampleSet=(13/490,11/245) ∧ misalignment exampleSet=0 ∧ halfRange exampleSet=1/28 := by
  obtain ⟨ha,hb⟩ := one_order Prod.fst (fun _ _ h => h.1)
  obtain ⟨hc,hd⟩ := one_order Prod.snd (fun _ _ h => h.2)
  obtain ⟨he,hf⟩ := one_order together (fun _ _ h => add_le_add h.1 h.2)
  simp only [misalignment,midChannels,midValue,halfRange,rangeSize,ha,hb,hc,hd,he,hf]
  norm_num [onePair,homogeneous,instant0,exampleRange,rate,partner,lag,window,speed,together]

end SingleImage

section DoubleImage

def projectedD (S : Set Channels) := {d : ℝ | ∃ v ∈ S, together v=d/28}

theorem one_projection (d : ℝ) :
    d ∈ projectedD exampleSet ↔ d=1 ∨ d ∈ Icc (12/5:ℝ) 3 := by
  have hf (p : ℝ) : together (onePair p) = (p-1)/28 := by
    norm_num [onePair,homogeneous,instant0,exampleRange,partner,lag,window,speed,together]
    ring
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨T,hT,rfl⟩ := (train_image instant0 1).mp hv.1
    obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp hT
    have hp : Admits exampleRange q := T.valid _ (by simp [hq])
    have hh : expected T instant0=onePair q := by
      simp [expected,hq,onePair,homogeneous,Buried.testSum]
    rw [hh,hf] at he
    rw [hh,one_cost hp] at hv
    rcases hv with h|h
    · left;linarith only [he,h]
    have hb : q ≤ 4 := hp.2
    exact Or.inr ⟨by linarith only [he,h],by linarith only [he,hb]⟩
  intro h
  have hh : Admits exampleRange (d+1) := by
    norm_num [Admits,exampleRange]
    rcases h with h|⟨h,k⟩ <;> constructor <;> linarith
  refine ⟨_,(one_cost hh).mpr ?_,by rw [hf,add_sub_cancel_right]⟩
  rcases h with h|h
  · exact Or.inl (by linarith only [h])
  exact Or.inr (by linarith only [h.1])

def aligned (d : ℝ) : Channels := (13*d/980,22*d/980)

theorem aligned_sum (d : ℝ) : together (aligned d)=d/28 := by unfold aligned together; ring

theorem aligned_rule {d : ℝ} (hd : d ∈ Icc (4:ℝ) (52/11)) :
    compatibleGain calibrationExample (aligned d) := by
  have he : aligned d=rescale (d/4) calibrationExample.c := by
    ext <;> norm_num [aligned,rescale,calibrationExample] <;> ring
  refine ⟨d/4,⟨?_,?_⟩,?_⟩
  · change 1 ≤ d/4
    linarith only [hd.1]
  · change d/4 ≤ 13/11
    linarith only [hd.2]
  rw [he]
  norm_num [gap₁,calibrationExample]

theorem packed_test {d : ℝ} (hd : d ∈ Icc (4:ℝ) (52/11)) :
    (aligned d).1 ≤ highShare instant0 1 0 d ↔ d=4 ∨ 45/11 ≤ d := by
  have hp : 0 < 1+d-fixedExcess exampleRange 1 0+3 := by
    norm_num [fixedExcess,exampleRange]
    linarith only [hd.1]
  have he : (highShare instant0 1 0 d-(aligned d).1) *
      (1+d-fixedExcess exampleRange 1 0+3) = (d-4)*(11*d-45)/490 := by
    norm_num [highShare,spreadScale,instant0,lag,window,speed,exampleRange,reducedTotal,
      rate,remainderP,fixedExcess,aligned]
    have hd₀ : 0 < d := by linarith only [hd.1]
    field_simp
    ring
  rw [←sub_nonneg,←mul_le_mul_iff_of_pos_right hp,zero_mul,he,le_div_iff₀ (by norm_num),zero_mul]
  constructor
  · intro h
    rcases hd.1.eq_or_lt with h₀|h₀
    · exact Or.inl h₀.symm
    exact Or.inr (by linarith only [nonneg_of_mul_nonneg_right h (sub_pos.mpr h₀)])
  rintro (rfl|h)
  · norm_num
  exact mul_nonneg (sub_nonneg.mpr hd.1) (by linarith only [h])

theorem balanced_test {d : ℝ} (hd : d ∈ Icc (4:ℝ) (52/11)) :
    lowShare instant0 2 d ≤ (aligned d).1 := by
  have hp : 0 < 1+d/2+3 := by linarith only [hd.1]
  have he : ((aligned d).1-lowShare instant0 2 d)*(1+d/2+3) = d*(52-11*d)/980 := by
    norm_num [lowShare,spreadScale,instant0,lag,window,speed,exampleRange,rate,aligned]
    have hd₀ : 0 < d := by linarith only [hd.1]
    field_simp
    ring
  rw [←sub_nonneg,←mul_le_mul_iff_of_pos_right hp,zero_mul,he]
  exact div_nonneg (mul_nonneg (by linarith only [hd.1]) (by linarith only [hd.2])) (by norm_num)

theorem twin_projection (d : ℝ) :
    d ∈ projectedD twinSet ↔ d=4 ∨ d ∈ Icc (45/11:ℝ) (52/11) := by
  have hz : together (aligned d)=spreadScale instant0*d := by
    rw [aligned_sum]
    norm_num [spreadScale,instant0,lag,window,speed,exampleRange]
    ring
  have he := finite_image instant0 (N:=2) (by decide) hz
  constructor
  · rintro ⟨v,hv,ht⟩
    obtain ⟨u,hu,rfl⟩ := silent_reading calibrationExample instant0 (by rfl) hv
    norm_num [together,rescale,calibrationExample] at ht
    norm_num [calibrationExample] at hu
    have heq : d=4*u := by linarith only [ht]
    have hd : d ∈ Icc (4:ℝ) (52/11) :=
      ⟨by linarith only [hu.1,heq],by linarith only [hu.2,heq]⟩
    have hr : rescale u calibrationExample.c=aligned d := by
      rw [heq]
      ext <;> norm_num [rescale,calibrationExample,aligned] <;> ring
    rw [hr] at hv
    obtain ⟨k,m,⟨hk,hm⟩,_,hw⟩ := he.mp hv.1
    rcases (show k=0 ∧ m=1 ∨ k=1 ∧ m=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · norm_num [Admits,remainderP,fixedExcess,exampleRange] at hm
      exact Or.inl (by linarith only [hd.1,hm.2])
    rcases (packed_test hd).mp hw with hp|hp
    · exact Or.inl hp
    exact Or.inr ⟨hp,hd.2⟩
  intro h
  have hd : d ∈ Icc (4:ℝ) (52/11) := by
    rcases h with h|⟨h₁,h₂⟩
    · rw [h];norm_num
    exact ⟨by linarith only [h₁],h₂⟩
  have hv : aligned d ∈ imagePairs instant0 2 := by
    refine he.mpr ⟨1,0,⟨rfl,?_⟩,balanced_test hd,(packed_test hd).mpr (h.imp_right And.left)⟩
    norm_num [Admits,remainderP,fixedExcess,exampleRange]
    constructor <;> linarith only [hd.1,hd.2]
  exact ⟨_,(blind_equiv calibrationExample instant0 hv).mpr (aligned_rule hd),aligned_sum d⟩

end DoubleImage

section Uncalibrated

def adjusted (Y : Components) (f : ℝ) : Components :=
  { Y with compression := Y.compression+Y.friction-f, friction := f }
def returned : Components :=
  ⟨(-2638428312104531795529365109289003/24655676962573327040166862736326656),(156/2695),(71497785806199888993551625945870551/123278384812866635200834313681633280),(-27283418/182721),(1236488/946827),(-1236488/946827)⟩
def exactDrag := 8/11 - 116/7 * Real.log (113/112)

theorem returned_gain : closeSum returned = (-19771943/132888) ∧ numerical returned = (-27283418/182721) := by
  norm_num [returned,closeSum,numerical]

theorem adjustment_closed (Y : Components) (f : ℝ) : closeSum (adjusted Y f)=closeSum Y := by
  simp only [closeSum,adjusted]
  ring

theorem drag_rounded : |exactDrag-returned.friction| ≤ (29/287362202360994487647632432824320) := by
  rw [exactDrag,abs_le]
  simp only [returned]
  constructor <;> linarith only [bound_runtime_log.1,bound_runtime_log.2]

variable (D B : ℝ)
theorem returned_real :
    blindEstimate calibrationExample instant0 (checkFlow D B) checkClock twinSteps 2 =
    adjusted returned exactDrag := by
  rw [twin_target]
  simp only [estimate,complete,Fan.assemble,predictedGain,predictedDrag,coefficient,
    step_trial.1,step_trial.2,runtime_scale,check_shifts]
  norm_num [twinSteps,fromPair,instant0,twinCenter,rescale,calibrationExample,shockSlope,
    exampleRange,window,lag,speed,thin,max_def,span,adjusted,returned,exactDrag]
  all_goals ring

variable (ξ z : ℝ) (T : Buried.Train exampleRange)
    (hn : T.points.length=2) (hv : couldRead calibrationExample instant0 (checkFlow D B) ξ T 0 0)

theorem checked_alpha : (checkFlow D B).α ≠ 0 := by norm_num [checkFlow]

include hn hv in
theorem returned_certificate :
    Certificate (checkFlow D B) ξ z checkClock T twinSteps returned (41051743194427783949661776118079/3160984225970939364123956761067520) := by
  have hi : twinSet.Nonempty := ⟨_,mixed_ok⟩
  have h := blind_certificate calibrationExample instant0 (checkFlow D B) ξ z checkClock T
    twin_time (checked_alpha D B) (policy_positive (checkFlow D B) twin_time (picardRule 1))
    hn (le_refl 0) (le_refl 0) (by norm_num [calibrationExample]) hv
  rw [←error_eq calibrationExample instant0 hi (by decide),twin_cost,returned_real] at h
  rw [show ((41051743194427783949661776118079/3160984225970939364123956761067520) : ℝ)=1/77+(29/287362202360994487647632432824320) by norm_num]
  exact replay_bound h (by norm_num) (adjustment_closed _ _).symm rfl rfl rfl rfl drag_rounded

theorem returned_sharp (K : ℝ) :
    (∀ U : Buried.Train exampleRange, U.points.length=2 →
      couldRead calibrationExample instant0 (checkFlow D B) ξ U 0 0 →
      |observedError (checkFlow D B) checkClock U ξ z twinSteps| ≤ K) ↔
      (27285791/182721) ≤ K := by
  have hi : twinSet.Nonempty := ⟨_,mixed_ok⟩
  have h := blind_scalar calibrationExample instant0 (checkFlow D B) ξ z checkClock (K:=K)
    twin_time (checked_alpha D B) (policy_positive (checkFlow D B) twin_time (picardRule 1))
    (le_refl 0) (le_refl 0) (by norm_num [calibrationExample]) hi 0
  rw [←error_eq calibrationExample instant0 hi (by decide),twin_cost,returned_real] at h
  have ht : numerical (adjusted returned exactDrag)=(-27283418/182721) := returned_gain.2
  rw [ht,sub_zero,show |((-27283418/182721) : ℝ)|+1/77=(27285791/182721) by
    rw [abs_of_nonpos (by norm_num : ((-27283418/182721) : ℝ) ≤ 0)]
    norm_num] at h
  simpa only [blindScalar,sub_zero] using h

end Uncalibrated

section Calibrated

def oneSteps : List ℝ := [1/224,1/224]
def oneTrain : Buried.Train exampleRange := ⟨[2],by
  intro p hp
  simp only [List.mem_singleton] at hp
  rw [hp]
  norm_num [Admits,exampleRange]⟩

theorem one_time : Schedule exampleRange 0 oneSteps := by
  constructor <;> norm_num [oneSteps,exampleRange,window,speed]

theorem one_trial :
    Fan.product (picardRule 1) meanScale 0 oneSteps=112/113 ∧
      Fan.product implicitRule meanScale 0 oneSteps=225/227 := by
  norm_num [oneSteps,Fan.product,picardRule,meanScale,attenuation,Fan.iterate,implicitRule,
    thin,max_def]

def knownReturned : Components :=
  ⟨(-28325855704739874641860589125561631/493113539251466540803337254726533120),(13/490),(142924435872618961037738201129610527/493113539251466540803337254726533120),(-2480095/33222),(1236488/3770697),(-1236488/3770697)⟩
def knownDrag := 5/14 - 53/7 * Real.log (113/112)
def oneRadius := shockSlope exampleRange instant0 oneSteps.sum * halfRange exampleSet

theorem known_gain :
    closeSum knownReturned = (-19771943/265776) ∧ numerical knownReturned = (-2480095/33222) := by
  norm_num [knownReturned,closeSum,numerical]

theorem known_rounded : |knownDrag-knownReturned.friction| ≤ (53/1149448809443977950590529731297280) := by
  rw [knownDrag,abs_le]
  simp only [knownReturned]
  constructor <;> linarith only [bound_runtime_log.1,bound_runtime_log.2]

theorem known_radius : oneRadius=1/28 := by
  rw [oneRadius,one_coordinates.2.2]
  norm_num [shockSlope,oneSteps,instant0,exampleRange,window,speed,lag]

variable (D B : ℝ)

theorem one_target : hullReport (checkFlow D B) checkClock instant0 oneSteps 1 exampleSet =
    estimate exampleRange (checkFlow D B).α (checkFlow D B).L (picardRule 1) oneSteps
      1 instant0 (13/490,11/245) := by
  rw [hullReport,one_coordinates.1,one_coordinates.2.1]
  simp only [compensate,mul_zero,sub_zero,add_zero]
  exact replay_policy (checkFlow D B) (picardRule 1) _ oneTrain oneSteps instant0 one_time

theorem known_real : hullReport (checkFlow D B) checkClock instant0 oneSteps 1 exampleSet =
    adjusted knownReturned knownDrag := by
  rw [one_target]
  simp only [estimate,complete,Fan.assemble,predictedGain,predictedDrag,coefficient,
    one_trial.1,one_trial.2,runtime_scale,check_shifts]
  norm_num [oneSteps,fromPair,instant0,shockSlope,exampleRange,window,lag,speed,thin,max_def,
    span,adjusted,knownReturned,knownDrag]
  all_goals ring

variable {Ω : Type*} [MeasurableSpace Ω] (W : Aperture exampleRange Ω) (ξ z : ℝ)
    (T : Buried.Train exampleRange) (hw : exposure W=1/112) (hn : T.points.length=1)
    (hv : canRead W instant0 (checkFlow D B) T ξ (19/490) 0 examplePair)

include hw
theorem one_support :
    admissiblePairs W instant0 1 (19/490) 0 examplePair = exampleSet := by
  have h : mass (response W instant0)=1 := by
    rw [response_mass,hw]
    norm_num [instant0,lag,window,speed,exampleRange]
  simp only [admissiblePairs,reducePair,h,inv_one,one_smul,add_zero,div_one,exampleSet]

include hn hv in
theorem known_certificate :
    Certificate (checkFlow D B) ξ z checkClock T oneSteps knownReturned (41051743194427783949661776117813/1149448809443977950590529731297280) := by
  have h := certified_hull W instant0 (checkFlow D B) ξ z checkClock T
    one_time (checked_alpha D B) (policy_positive (checkFlow D B) one_time (picardRule 1))
    hn (by norm_num : (0:ℝ) ≤ 19/490) le_rfl hv
  rw [hullRadius,hullEstimate,one_support W hw,known_real] at h
  have he : shockSlope exampleRange instant0 oneSteps.sum * halfRange exampleSet=1/28 := known_radius
  rw [he] at h
  rw [show ((41051743194427783949661776117813/1149448809443977950590529731297280) : ℝ)=1/28+(53/1149448809443977950590529731297280) by norm_num]
  exact replay_bound h (by norm_num) (adjustment_closed _ _).symm rfl rfl rfl rfl known_rounded

theorem known_sharp (K : ℝ) :
    (∀ U : Buried.Train exampleRange, U.points.length=1 →
      canRead W instant0 (checkFlow D B) U ξ (19/490) 0 examplePair →
      |observedError (checkFlow D B) checkClock U ξ z oneSteps| ≤ K) ↔
      (4962563/66444) ≤ K := by
  have hi : consistent W instant0 1 (19/490) 0 examplePair := by
    rw [consistent,one_support W hw]
    obtain ⟨x,hx,_⟩ := (disconnected_example).1
    exact ⟨x,hx⟩
  have h := sharp_magnitude W instant0 (checkFlow D B) ξ z checkClock (K:=K)
    one_time (checked_alpha D B) (policy_positive (checkFlow D B) one_time (picardRule 1))
    (by norm_num : (0:ℝ) ≤ 19/490) (le_refl 0) hi
  have he : shockSlope exampleRange instant0 oneSteps.sum * halfRange exampleSet=1/28 := known_radius
  have ht : numerical (adjusted knownReturned knownDrag)=(-2480095/33222) := known_gain.2
  rw [hullRadius,hullEstimate,one_support W hw,known_real,he,ht,
    show |((-2480095/33222) : ℝ)|+1/28=(4962563/66444) by
    rw [abs_of_nonpos (by norm_num : ((-2480095/33222) : ℝ) ≤ 0)]
    norm_num] at h
  exact h

end Calibrated

section SharpIntervals

variable {N : ℕ} {H : List ℝ} (D B ξ z : ℝ)
variable (hs : Schedule exampleRange 0 H)
    (ht : H.sum=1/112) (S : Set Channels) (hi : S ⊆ imagePairs instant0 N)
    {M : ℝ} (hm : numerical (hullReport (checkFlow D B) checkClock instant0 H N S) = M)

include hs ht hi hm
theorem projected_error (u : ℝ) :
    (∃ T : Buried.Train exampleRange, T.points.length=N ∧ expected T instant0 ∈ S ∧
      observedError (checkFlow D B) checkClock T ξ z H = u) ↔
    ∃ d ∈ projectedD S, u=M-(d/28-midValue S together) := by
  have eq (T : Buried.Train exampleRange) (hT : T.points.length=N) :
      observedError (checkFlow D B) checkClock T ξ z H =
        M-(together (expected T instant0)-midValue S together) := by
    have hp : Fan.positive (resultT exampleRange (checkFlow D B).α checkClock H) :=
      policy_positive (checkFlow D B) hs (picardRule 1)
    have hh := hull_total (weak_hull_delta (checkFlow D B) checkClock instant0 T ξ z hs hT hp S)
    have he : shockSlope exampleRange instant0 H.sum=1 := by
      rw [ht]
      norm_num [shockSlope,instant0,lag,exampleRange,window,speed]
    rw [last_three (checkFlow D B) checkClock T ξ z hs hp,hm,he] at hh
    linarith only [hh]
  constructor
  · rintro ⟨T,hT,hv,rfl⟩
    let x := together (expected T instant0)
    refine ⟨28*x,⟨_,hv,by dsimp [x];ring⟩,?_⟩
    rw [eq T hT]
    dsimp [x]
    ring
  rintro ⟨d,⟨v,hv,h₁⟩,rfl⟩
  obtain ⟨T,hT,rfl⟩ := (train_image instant0 N).mp (hi hv)
  exact ⟨T,hT,hv,by rw [eq T hT,h₁]⟩
omit hs ht hi hm

theorem exact_twin_signed (u : ℝ) :
    (∃ T : Buried.Train exampleRange, T.points.length=2 ∧
      couldRead calibrationExample instant0 (checkFlow D B) ξ T 0 0 ∧
      observedError (checkFlow D B) checkClock T ξ z twinSteps = u) ↔
      u ∈ Icc (-27285791/182721) (-109126553/730884) ∨ u=(-2480095/16611) := by
  have hnum : numerical (hullReport (checkFlow D B) checkClock instant0 twinSteps 2 twinSet)
      = (-27283418/182721) := by
    rw [show hullReport (checkFlow D B) checkClock instant0 twinSteps 2 twinSet =
        adjusted returned exactDrag from returned_real D B]
    exact returned_gain.2
  have hi : twinSet ⊆ imagePairs instant0 2 := fun _ h => h.1
  have hh := projected_error D B ξ z twin_time (by norm_num [twinSteps]) twinSet hi hnum u
  have eq (T : Buried.Train exampleRange) (hT : T.points.length=2) :
      expected T instant0 ∈ twinSet ↔ couldRead calibrationExample instant0 (checkFlow D B) ξ T 0 0 :=
    some_response calibrationExample instant0 (checkFlow D B) T ξ (checked_alpha D B) hT
      le_rfl le_rfl (by norm_num [calibrationExample])
  have mid : midValue twinSet together=12/77 := by
    rw [midValue,mixed_floor,twin_ceiling]
    norm_num
  simp only [twin_projection,mid] at hh
  constructor
  · rintro ⟨T,hT,hv,hu⟩
    obtain ⟨d,hd,hz⟩ := hh.mp ⟨T,hT,(eq T hT).mpr hv,hu⟩
    rcases hd with hd|⟨hl,hr⟩
    · right;linarith only [hd,hz]
    exact Or.inl ⟨by linarith only [hz,hr],by linarith only [hz,hl]⟩
  intro hu
  have hu' : ∃ d : ℝ, (d=4 ∨ d ∈ Icc (45/11:ℝ) (52/11)) ∧
      u=(-27283418/182721)-(d/28-12/77) := by
    rcases hu with ⟨hl,hr⟩|he
    · refine ⟨28*((-27283418/182721)+12/77-u),Or.inr ⟨?_,?_⟩,?_⟩ <;> linarith only [hl,hr]
    exact ⟨4,Or.inl rfl,by linarith only [he]⟩
  obtain ⟨T,hT,hv,hq⟩ := hh.mpr hu'
  exact ⟨T,hT,(eq T hT).mp hv,hq⟩

theorem exact_known_signed {Ω : Type*} [MeasurableSpace Ω] (W : Aperture exampleRange Ω)
    (hw : exposure W=1/112) (u : ℝ) :
    (∃ T : Buried.Train exampleRange, T.points.length=1 ∧
      canRead W instant0 (checkFlow D B) T ξ (19/490) 0 examplePair ∧
      observedError (checkFlow D B) checkClock T ξ z oneSteps = u) ↔
      u ∈ Icc (-4962563/66444) (-6201424/83055) ∨ u=(-4957817/66444) := by
  have hnum : numerical (hullReport (checkFlow D B) checkClock instant0 oneSteps 1 exampleSet)
      = (-2480095/33222) := by
    rw [known_real D B]
    exact known_gain.2
  have hi : exampleSet ⊆ imagePairs instant0 1 := fun _ h => h.1
  have hh := projected_error D B ξ z one_time (by norm_num [oneSteps]) exampleSet hi hnum u
  have eq (T : Buried.Train exampleRange) (hT : T.points.length=1) :
      expected T instant0 ∈ exampleSet ↔
        canRead W instant0 (checkFlow D B) T ξ (19/490) 0 examplePair := by
    rw [←one_support W hw]
    exact support_iff W instant0 (checkFlow D B) ξ T (checked_alpha D B) hT (by norm_num) le_rfl
  have mid : midValue exampleSet together=1/14 := by
    have h := one_coordinates.2.1
    rw [misalignment,one_coordinates.1,together] at h
    dsimp only at h
    linarith only [h]
  simp only [one_projection,mid] at hh
  constructor
  · rintro ⟨T,hT,hv,hu⟩
    obtain ⟨d,hd,hz⟩ := hh.mp ⟨T,hT,(eq T hT).mpr hv,hu⟩
    rcases hd with hd|⟨hl,hr⟩
    · right;linarith only [hd,hz]
    exact Or.inl ⟨by linarith only [hz,hr],by linarith only [hz,hl]⟩
  intro hu
  have hu' : ∃ d : ℝ, (d=1 ∨ d ∈ Icc (12/5:ℝ) 3) ∧
      u=(-2480095/33222)-(d/28-1/14) := by
    rcases hu with ⟨hl,hr⟩|he
    · refine ⟨28*((-2480095/33222)+1/14-u),Or.inr ⟨?_,?_⟩,?_⟩ <;> linarith only [hl,hr]
    exact ⟨1,Or.inl rfl,by linarith only [he]⟩
  obtain ⟨T,hT,hv,hq⟩ := hh.mpr hu'
  exact ⟨T,hT,(eq T hT).mp hv,hq⟩

end SharpIntervals

theorem reported_pressure_sets (d : ℝ) :
    (d ∈ projectedD exampleSet ↔ d=(1) ∨ d ∈ Icc (12/5) (3)) ∧
    (d ∈ projectedD twinSet ↔ d=(4) ∨ d ∈ Icc (45/11) (52/11)) := by
  exact ⟨one_projection d,twin_projection d⟩

theorem reported_radii :
    oneRadius = (1/28) ∧
    blindError calibrationExample instant0 twinSteps 2 = (1/77) := by
  exact ⟨known_radius,twin_cost⟩

section Transition
variable (u : ℝ) (hu : 1 ≤ u) (hf : u ≤ 13/11)

/-- The known upper gain `u` varies while the reading is fixed. -/
def limited : Blind := { calibrationExample with high := u, ordered := hu }

def limitedSet := blindSet (limited u hu) instant0 2

include hf in
theorem limited_equiv (v : Channels) :
    v ∈ limitedSet u hu ↔ v ∈ twinSet ∧ together v ≤ u/7 := by
  constructor
  · intro hv
    obtain ⟨g,hg,he⟩ := silent_reading (limited u hu) instant0 (by rfl) hv
    have hh : g ≤ u := hg.2
    have hx : v=rescale g calibrationExample.c := he
    refine ⟨(blind_equiv calibrationExample instant0 hv.1).mpr ⟨g,⟨hg.1,hh.trans hf⟩,?_⟩,?_⟩
    · rw [hx]
      norm_num [gap₁,calibrationExample]
    rw [hx]
    norm_num [together,rescale,calibrationExample]
    linarith only [hh]
  rintro ⟨hv,hs⟩
  obtain ⟨g,hg,he⟩ := silent_reading calibrationExample instant0 (by rfl) hv
  rw [he] at hs
  norm_num [together,rescale,calibrationExample] at hs
  refine (blind_equiv (limited u hu) instant0 hv.1).mpr ⟨g,⟨hg.1,?_⟩,?_⟩
  · change g ≤ u
    linarith only [hs]
  rw [he]
  norm_num [gap₁,calibrationExample,limited]

include hf in
theorem limited_projection (d : ℝ) :
    d ∈ projectedD (limitedSet u hu) ↔ d=4 ∨ d ∈ Icc (45/11:ℝ) (4*u) := by
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨ht,hx⟩ := (limited_equiv u hu hf v).mp hv
    rw [he] at hx
    rcases (twin_projection d).mp ⟨v,ht,he⟩ with h|h
    · exact Or.inl h
    exact Or.inr ⟨h.1,by linarith only [hx]⟩
  intro h
  have hd : d ≤ 4*u := by
    rcases h with h|h
    · linarith only [h,hu]
    exact h.2
  obtain ⟨v,hv,he⟩ := (twin_projection d).mpr
    (h.imp_right fun k => ⟨k.1,by linarith only [hd,hf]⟩)
  exact ⟨v,(limited_equiv u hu hf v).mpr ⟨hv,he.le.trans (by linarith only [hd])⟩,he⟩

include hf in
theorem limited_limits :
    IsLeast (together '' limitedSet u hu) (4/28) ∧
    IsGreatest (together '' limitedSet u hu) ((if 45/44 ≤ u then 4*u else 4)/28) := by
  have same (d : ℝ) : d/28 ∈ together '' limitedSet u hu ↔ d=4 ∨ d ∈ Icc (45/11:ℝ) (4*u) :=
    limited_projection u hu hf d
  have bounds (x : ℝ) (h : x ∈ together '' limitedSet u hu) :
      28*x=4 ∨ 28*x ∈ Icc (45/11:ℝ) (4*u) :=
    (same (28*x)).mp (by convert h using 1; ring)
  refine ⟨⟨(same 4).mpr (.inl rfl),?_⟩,⟨(same _).mpr ?_,?_⟩⟩
  · intro x h
    rcases bounds x h with he|⟨hl,hr⟩ <;> linarith
  · split
    · right
      exact ⟨by linarith,le_rfl⟩
    exact Or.inl rfl
  intro x h
  split <;> rcases bounds x h with he|⟨hl,hr⟩ <;> linarith

def transitionRadius (g : ℝ) := if 45/44 ≤ g then (g-1)/14 else 0

include hf in
theorem calibrated_cost :
    blindError (limited u hu) instant0 twinSteps 2=transitionRadius u := by
  have h : (limitedSet u hu).Nonempty :=
    ⟨_,(limited_equiv u hu hf _).mpr ⟨mixed_ok,by
      rw [mixed_match];norm_num [together,calibrationExample]; linarith only [hu]⟩⟩
  rw [error_eq (limited u hu) instant0 h (by decide),blindRadius,halfRange,rangeSize]
  change shockSlope exampleRange instant0 twinSteps.sum *
      ((maxValue (limitedSet u hu) together-minValue (limitedSet u hu) together)/2) = _
  rw [show minValue (limitedSet u hu) together=4/28 from
    (limited_limits u hu hf).1.csInf_eq,
    show maxValue (limitedSet u hu) together=(if 45/44 ≤ u then 4*u else 4)/28 from
    (limited_limits u hu hf).2.csSup_eq]
  norm_num [shockSlope,instant0,twinSteps,lag,exampleRange,window,speed,transitionRadius]
  split <;> ring

include hf in
theorem transition_minimax (P : FlowData) (ξ z : ℝ) (σ : Policy) (ha : P.α≠0) (K : ℝ) :
    (∃ Y : Components, ∀ U : Buried.Train exampleRange, U.points.length=2 →
      couldRead (limited u hu) instant0 P ξ U 0 0 →
      Certificate P ξ z (policyAdvance exampleRange σ) U twinSteps Y K) ↔
      transitionRadius u ≤ K := by
  have h : (limitedSet u hu).Nonempty :=
    ⟨_,(limited_equiv u hu hf _).mpr ⟨mixed_ok,by
      rw [mixed_match];norm_num [together,calibrationExample];linarith only [hu]⟩⟩
  rw [←calibrated_cost u hu hf,error_eq (limited u hu) instant0 h (by decide)]
  exact full_blind_minimax (limited u hu) instant0 P ξ z _ twin_time ha
    (policy_positive P twin_time σ) le_rfl le_rfl (by norm_num [limited,calibrationExample]) h

theorem calibration_jump :
    (∀ g ∈ Ico (1:ℝ) (45/44), transitionRadius g=0) ∧ transitionRadius (45/44) = 1/616 := by
  exact ⟨fun _ h => if_neg (not_le.mpr h.2),by norm_num [transitionRadius]⟩


theorem discontinuous_radius :
    ¬ ContinuousWithinAt transitionRadius (Icc (1:ℝ) (13/11)) (45/44) := by
  intro hc
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousWithinAt_iff.mp hc (1/700) (by norm_num)
  let x := (45/44:ℝ)-min (1/88) (δ/2)
  have hmin : 0 < min (1/88:ℝ) (δ/2) := lt_min (by norm_num) (by positivity)
  have hx : x ∈ Ico (1:ℝ) (45/44) := by
    unfold x
    exact ⟨by linarith only [min_le_left (1/88:ℝ) (δ/2)],by linarith only [hmin]⟩
  have hd : dist x (45/44) < δ := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx.2)]
    unfold x
    linarith only [min_le_right (1/88:ℝ) (δ/2),hδ]
  have he : x ∈ Icc (1:ℝ) (13/11) := ⟨hx.1,hx.2.le.trans (by norm_num)⟩
  have hl := hh he hd
  rw [calibration_jump.1 x hx,calibration_jump.2] at hl
  rw [Real.dist_eq] at hl
  linarith only [(abs_lt.mp hl).1]

end Transition

/-! General calibration diagram for a two-tile observation formed
from the two endpoints of an arbitrary pressure prior. -/
section EndpointFamily
variable (a : Range)

def baseD := (a.hi-1)+(a.lo-1)
def rayFraction := (rate a.hi + rate a.lo)/baseD a
def railEnd := 8*rayFraction a/(1-rayFraction a)
def railStart := (a.hi-1)+(rayFraction a*(a.hi-1+4)-rate a.hi)/(1-rayFraction a)-(a.lo-1)

theorem baseD_pos : 0 < baseD a :=
  add_pos (sub_pos.mpr (a.strong.trans_le a.valid)) (sub_pos.mpr a.strong)

theorem rate_between {p : ℝ} (hp : 1 < p) : 0 < rate p ∧ rate p < p-1 := by
  have hp₁ : 0 < p+3 := by linarith
  have hp₂ := sub_pos.mpr hp
  unfold rate
  exact ⟨by positivity,(div_lt_iff₀ hp₁).mpr (by nlinarith only [hp₂])⟩

theorem ray_bounds : 0 < rayFraction a ∧ rayFraction a < 1 := by
  obtain ⟨h₁,h₂⟩ := rate_between a.strong
  obtain ⟨h₃,h₄⟩ := rate_between (a.strong.trans_le a.valid)
  exact ⟨div_pos (add_pos h₃ h₁) (baseD_pos a),
    (div_lt_one (baseD_pos a)).mpr (add_lt_add h₄ h₂)⟩

theorem fraction_identity : rayFraction a*baseD a = rate a.hi + rate a.lo :=
  div_mul_cancel₀ _ (baseD_pos a).ne'

theorem rail_factor (d : ℝ) (hd : baseD a ≤ d) :
    (rate a.hi+rate (1+d-(a.hi-1))-rayFraction a*d)*(d-(a.hi-1)+4)=
      (1-rayFraction a)*(d-baseD a)*(d-railStart a) := by
  have hl : 0 < a.lo+3 := by linarith only [a.strong]
  have hq : 0 < 1+d-(a.hi-1)+3 := by unfold baseD at hd;linarith only [hd,a.strong]
  have hf : 0 < 1-rayFraction a := sub_pos.mpr (ray_bounds a).2
  have he : rate (1+d-(a.hi-1))*(d-(a.hi-1)+4)=(d-(a.hi-1))^2 := by
    unfold rate
    field_simp
    ring
  have hh : rate a.lo*(a.lo-1+4)=(a.lo-1)^2 := by
    rw [show a.lo-1+4=a.lo+3 by ring]
    exact div_mul_cancel₀ _ hl.ne'
  have hs : (1-rayFraction a)*(railStart a-(a.hi-1)+(a.lo-1))=
      rayFraction a*(a.hi-1+4)-rate a.hi := by
    unfold railStart
    field_simp
    ring
  have hn := fraction_identity a
  unfold baseD at hn ⊢
  linear_combination he - hh - (a.lo-1+4)*hn + (d-((a.hi-1)+(a.lo-1)))*hs

theorem rail_cut (d : ℝ) (hd : baseD a ≤ d) :
    rayFraction a*d ≤ rate a.hi+rate (1+d-(a.hi-1)) ↔
      d=baseD a ∨ railStart a ≤ d := by
  have hq : 0 < d-(a.hi-1)+4 := by unfold baseD at hd;linarith only [hd,a.strong]
  have hf : 0 < 1-rayFraction a := sub_pos.mpr (ray_bounds a).2
  rw [←sub_nonneg,←mul_le_mul_iff_of_pos_right hq,zero_mul,rail_factor a d hd]
  rcases hd.eq_or_lt with rfl|hh
  · simp
  rw [or_iff_right hh.ne',←sub_nonneg (a:=d) (b:=railStart a)]
  exact mul_nonneg_iff_of_pos_left (mul_pos hf (sub_pos.mpr hh))

theorem mean_cut (d : ℝ) (hd : baseD a ≤ d) :
    2*rate (1+d/2) ≤ rayFraction a*d ↔ d ≤ railEnd a := by
  have h₀ : 0 < d := (baseD_pos a).trans_le hd
  have hp : 0 < 1+d/2+3 := by linarith only [h₀]
  have hq : 0 < d+8 := by positivity
  have hm : 2*rate (1+d/2)=d^2/(d+8) := by unfold rate;field_simp;ring
  rw [hm,div_le_iff₀ hq,railEnd,le_div_iff₀ (sub_pos.mpr (ray_bounds a).2)]
  constructor
  · intro h
    apply (mul_le_mul_iff_of_pos_left h₀).mp
    linarith only [h]
  intro h
  linarith only [mul_le_mul_of_nonneg_left h h₀.le]

variable {a} (s : Instant a)

def ray (d : ℝ) := rowPair s d (spreadScale s*(rayFraction a*d))
theorem on_ray (d : ℝ) : together (ray s d)=spreadScale s*d := row_total ..

theorem ray_fits (d : ℝ) (hd : baseD a ≤ d) :
    ray s d ∈ imagePairs s 2 ↔
      d ≤ 2*(a.hi-1) ∧ d ≤ railEnd a ∧ (d=baseD a ∨ railStart a ≤ d) := by
  rw [finite_image s (by decide : 0 < (2:ℕ)) (on_ray s d)]
  have h₁ : lowShare s 2 d ≤ (ray s d).1 ↔ d ≤ railEnd a := by
    simp only [lowShare,ray,rowPair,Nat.cast_ofNat,mul_le_mul_iff_of_pos_left (scale_positive s)]
    exact mean_cut a d hd
  have h₂ : (ray s d).1 ≤ highShare s 1 0 d ↔ d=baseD a ∨ railStart a ≤ d := by
    simp only [highShare,ray,rowPair,mul_le_mul_iff_of_pos_left (scale_positive s),
      fixedExcess,remainderP,reducedTotal,Nat.cast_zero,Nat.cast_one,one_mul,zero_mul,add_zero]
    exact rail_cut a d hd
  constructor
  · rintro ⟨k,m,⟨hk,hm⟩,hx,hy⟩
    refine ⟨?_,h₁.mp hx,?_⟩
    · norm_num [Admits,remainderP,fixedExcess] at hm
      rcases (show k=0 ∧ m=1 ∨ k=1 ∧ m=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        norm_num at hm <;> linarith only [hm.2,a.valid]
    rcases (show k=0 ∧ m=1 ∨ k=1 ∧ m=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · norm_num [Admits,remainderP,fixedExcess] at hm
      left
      unfold baseD at hd ⊢
      linarith only [hd,hm.2]
    exact h₂.mp hy
  rintro ⟨hh,hc,hk⟩
  refine ⟨1,0,⟨rfl,?_⟩,h₁.mpr hc,h₂.mpr hk⟩
  norm_num [Admits,remainderP,fixedExcess]
  unfold baseD at hd
  exact ⟨by linarith only [hd],by linarith only [hh]⟩

theorem ray_origin : ray s (baseD a) ∈ imagePairs s 2 := by
  have h : admissibleRow a 2 1 0 (baseD a) := by
    norm_num [admissibleRow,remainderP,fixedExcess,Admits,baseD]
    constructor <;> linarith only [a.valid]
  have he : ray s (baseD a) = rowPair s (baseD a) (highShare s 1 0 (baseD a)) := by
    have hx : remainderP a 1 0 (baseD a)=a.lo := by
      norm_num [remainderP,fixedExcess,baseD];ring
    simp [ray,highShare,reducedTotal,hx,fraction_identity]
  rw [he]
  exact concentrated_high s h

theorem ray_scale (u : ℝ) :
    rescale u (ray s (baseD a)) = ray s (u*baseD a) := by
  ext <;> simp only [rescale,ray,rowPair] <;> ring

variable (g : ℝ) (hg : 1 ≤ g)

def endObservation : Blind where
  low := 1
  high := g
  c := ray s (baseD a)
  e := 0
  pos := by norm_num
  ordered := hg
  first := (pair_nonnegative s (ray_origin s)).1
  second := (pair_nonnegative s (ray_origin s)).2
  noise := le_rfl
  live := by rw [on_ray,add_zero]; exact mul_pos (scale_positive s) (baseD_pos a)

def responseSet := blindSet (endObservation s g hg) s 2

theorem ray_possible (d : ℝ) :
    (∃ v ∈ responseSet s g hg, together v = spreadScale s*d) ↔
    d ∈ Icc (baseD a) (g*baseD a) ∧ ray s d ∈ imagePairs s 2 := by
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨u,hu,hx⟩ := silent_reading (endObservation s g hg) s rfl hv
    have hy : v = ray s (u*baseD a) := hx.trans (ray_scale s u)
    rw [hy,on_ray] at he
    have hd := mul_left_cancel₀ (scale_positive s).ne' he
    rw [←hd]
    exact ⟨⟨le_mul_of_one_le_left (baseD_pos a).le hu.1,
      mul_le_mul_of_nonneg_right hu.2 (baseD_pos a).le⟩,hy ▸ hv.1⟩
  rintro ⟨hd,hv⟩
  refine ⟨_,(blind_equiv (endObservation s g hg) s hv).mpr ?_,on_ray s d⟩
  refine ⟨d/baseD a,⟨(one_le_div (baseD_pos a)).mpr hd.1,
    (div_le_iff₀ (baseD_pos a)).mpr hd.2⟩,?_⟩
  change gap₁ (rescale _ (ray s (baseD a))) (ray s d) ≤ _*0
  rw [ray_scale,div_mul_cancel₀ _ (baseD_pos a).ne']
  simp [gap₁]

def cutoff (a : Range) (g : ℝ) := min (g*baseD a) (min (2*(a.hi-1)) (railEnd a))

include s hg in
theorem cutoff_least : baseD a ≤ cutoff a g := by
  have h := (ray_fits s _ le_rfl).mp (ray_origin s)
  exact le_min (le_mul_of_one_le_left (baseD_pos a).le hg) (le_min h.1 h.2.1)

theorem exact_ray (d : ℝ) :
    (∃ v ∈ responseSet s g hg, together v=spreadScale s*d) ↔
      d=baseD a ∨ d ∈ Icc (max (baseD a) (railStart a)) (cutoff a g) := by
  rw [ray_possible]
  constructor
  · rintro ⟨⟨hl,hh⟩,hv⟩
    obtain ⟨h₁,h₂,he|he⟩ := (ray_fits s d hl).mp hv
    · exact Or.inl he
    exact Or.inr ⟨max_le hl he,le_min hh (le_min h₁ h₂)⟩
  rintro (rfl|⟨hl,hh⟩)
  · exact ⟨⟨le_rfl,le_mul_of_one_le_left (baseD_pos a).le hg⟩,ray_origin s⟩
  have hx := (max_le_iff.mp hl).1
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hh
  exact ⟨⟨hx,h₁⟩,(ray_fits s d hx).mpr
    ⟨(le_min_iff.mp h₂).1,(le_min_iff.mp h₂).2,Or.inr (max_le_iff.mp hl).2⟩⟩

end EndpointFamily

section RayBounds
variable (a : Range)
def highExcess := a.hi-1
def lowExcess := a.lo-1
def divider := highExcess a*lowExcess a+2*baseD a

theorem ends_positive : 0 < lowExcess a ∧ lowExcess a ≤ highExcess a :=
  ⟨sub_pos.mpr a.strong,sub_le_sub_right a.valid _⟩

theorem divider_pos : 0 < divider a := by
  have hh := ends_positive a
  exact add_pos (mul_pos (hh.1.trans_le hh.2) hh.1)
    (mul_pos (by norm_num) (baseD_pos a))

theorem end_closed :
    railEnd a = baseD a + 2*(highExcess a-lowExcess a)^2 / divider a := by
  have hh : 0 < a.hi+3 := by linarith only [a.valid,a.strong]
  have hl : 0 < a.lo+3 := by linarith only [a.strong]
  have hp := baseD_pos a
  have hq := divider_pos a
  unfold railEnd
  rw [div_eq_iff (sub_pos.mpr (ray_bounds a).2).ne']
  unfold rayFraction rate
  field_simp
  unfold divider highExcess lowExcess baseD
  ring

theorem start_closed :
    railStart a = highExcess a + 2*highExcess a*(highExcess a-lowExcess a)/divider a := by
  have hh : 0 < a.hi+3 := by linarith only [a.valid,a.strong]
  have hl : 0 < a.lo+3 := by linarith only [a.strong]
  have hp := baseD_pos a
  have hq := divider_pos a
  unfold railStart
  rw [sub_eq_iff_eq_add,add_comm (a.hi-1),←eq_sub_iff_add_eq,
    div_eq_iff (sub_pos.mpr (ray_bounds a).2).ne']
  unfold rayFraction rate
  field_simp
  unfold divider highExcess lowExcess baseD
  ring

theorem ray_cap :
    railStart a < railEnd a ∧ baseD a ≤ railEnd a ∧ railEnd a ≤ 2*highExcess a := by
  have hx := ends_positive a
  have hn := divider_pos a
  have hh : 0 < highExcess a := hx.1.trans_le hx.2
  rw [end_closed,start_closed]
  have h₁ : 0 < lowExcess a^2*(highExcess a+4) :=
    mul_pos (pow_pos hx.1 _) (by positivity)
  have h₂ : 0 ≤ lowExcess a*(highExcess a-lowExcess a)*(highExcess a+4) :=
    mul_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)) (by positivity)
  refine ⟨?_,le_add_of_nonneg_right (by positivity),?_⟩
  · field_simp
    rw [div_lt_div_iff_of_pos_right hn]
    unfold divider highExcess lowExcess baseD at *
    linarith only [h₁]
  field_simp
  rw [div_le_iff₀ hn]
  unfold divider highExcess lowExcess baseD at *
  linarith only [h₂]

theorem cutoff_closed (g : ℝ) : cutoff a g = min (g*baseD a) (railEnd a) := by
  exact congrArg (min (g*baseD a)) (min_eq_right (ray_cap a).2.2)

end RayBounds

section CalibrationLaw
variable {a : Range} (s : Instant a) (g : ℝ) (hg : 1 ≤ g)

def criticalRatio (a : Range) := railStart a/baseD a
def largestD (a : Range) (g : ℝ) :=
  if criticalRatio a ≤ g then min (g*baseD a) (railEnd a) else baseD a

def endpointRadius (a : Range) (t g : ℝ) := 2*t*(largestD a g-baseD a)

theorem ray_extremes :
    IsLeast (together '' responseSet s g hg) (spreadScale s*baseD a) ∧
    IsGreatest (together '' responseSet s g hg) (spreadScale s*largestD a g) := by
  have same (d : ℝ) : spreadScale s*d ∈ together '' responseSet s g hg ↔
      d=baseD a ∨ d ∈ Icc (max (baseD a) (railStart a)) (cutoff a g) := exact_ray s g hg d
  have hb (x : ℝ) (h : x ∈ together '' responseSet s g hg) :
      x/spreadScale s=baseD a ∨ x/spreadScale s ∈ Icc (max (baseD a) (railStart a)) (cutoff a g) :=
    (same _).mp (by rw [mul_div_cancel₀ _ (scale_positive s).ne'];exact h)
  have pos := scale_positive s
  have ho := cutoff_least s g hg
  refine ⟨⟨(same _).mpr (.inl rfl),?_⟩,⟨(same _).mpr ?_,?_⟩⟩
  · intro x h
    rw [mul_comm,←le_div_iff₀ pos]
    rcases hb x h with he|he
    · exact he.ge
    exact (max_le_iff.mp he.1).1
  · rw [largestD,←cutoff_closed]
    split
    · rename_i hq
      right
      exact ⟨max_le ho (le_min ((div_le_iff₀ (baseD_pos a)).mp hq)
        (le_min ((ray_cap a).1.le.trans (ray_cap a).2.2) (ray_cap a).1.le)),le_rfl⟩
    exact Or.inl rfl
  intro x h
  rw [mul_comm,←div_le_iff₀ pos,largestD,←cutoff_closed]
  split
  · rcases hb x h with he|he
    · exact he.le.trans ho
    exact he.2
  rename_i hq
  rcases hb x h with he|he
  · exact he.le
  exact (hq ((div_le_iff₀ (baseD_pos a)).mpr
    (((max_le_iff.mp he.1).2.trans he.2).trans (min_le_left _ _)))).elim

theorem end_nonempty : (responseSet s g hg).Nonempty := by
  obtain ⟨v,hv,_⟩ := (ray_extremes s g hg).1.1
  exact ⟨v,hv⟩

theorem end_radius (H : List ℝ) :
    blindRadius (endObservation s g hg) s H 2 = endpointRadius a H.sum g := by
  obtain ⟨h₁,h₂⟩ := ray_extremes s g hg
  rw [blindRadius,halfRange,rangeSize]
  change shockSlope a s H.sum *
      ((maxValue (responseSet s g hg) together-minValue (responseSet s g hg) together)/2) = _
  rw [show minValue (responseSet s g hg) together=spreadScale s*baseD a from h₁.csInf_eq,
    show maxValue (responseSet s g hg) together=spreadScale s*largestD a g from h₂.csSup_eq]
  have hp := Buried.lag_pos a s.property.1
  unfold endpointRadius spreadScale shockSlope
  field_simp
  ring

theorem end_minimax (P : FlowData) (ξ z : ℝ) (Φ : Advance) (ha : P.α≠0)
    {H : List ℝ} (hs : Schedule a 0 H) (hp : Fan.positive (resultT a P.α Φ H)) (K : ℝ) :
    (∃ Y : Components, ∀ U : Buried.Train a, U.points.length=2 →
      couldRead (endObservation s g hg) s P ξ U 0 0 → Certificate P ξ z Φ U H Y K) ↔
      endpointRadius a H.sum g ≤ K := by
  rw [←end_radius s g hg H]
  exact full_blind_minimax (endObservation s g hg) s P ξ z _ hs ha hp le_rfl le_rfl
    (by norm_num [endObservation]) (end_nonempty s g hg)

theorem critical_test (a : Range) :
    1 < criticalRatio a ↔ lowExcess a*divider a < 2*highExcess a*(highExcess a-lowExcess a) := by
  rw [criticalRatio,one_lt_div (baseD_pos a),start_closed]
  change highExcess a+lowExcess a < _ ↔ _
  rw [add_lt_add_iff_left,lt_div_iff₀ (divider_pos a)]

theorem threshold_value (a : Range) (t : ℝ) :
    endpointRadius a t (criticalRatio a)=2*t*(railStart a-baseD a) := by
  rw [endpointRadius,largestD,if_pos le_rfl,criticalRatio,div_mul_cancel₀ _ (baseD_pos a).ne',
    min_eq_left (ray_cap a).1.le]

theorem calibration_classification (a : Range) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (endpointRadius a t) (Ici 1) ↔ criticalRatio a ≤ 1 := by
  constructor
  · intro h
    by_contra! hf
    have hp := (one_lt_div (baseD_pos a)).mp hf
    have he : 0 < endpointRadius a t (criticalRatio a) := by
      rw [threshold_value]
      exact mul_pos (by positivity) (sub_pos.mpr hp)
    obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.mp
      (h (criticalRatio a) hf.le) _ he
    let x := criticalRatio a-min ((criticalRatio a-1)/2) (δ/2)
    have hx : x < criticalRatio a := sub_lt_self _ (lt_min (half_pos (sub_pos.mpr hf)) (by positivity))
    have hy : x ∈ Ici 1 := by
      change 1 ≤ criticalRatio a-min ((criticalRatio a-1)/2) (δ/2)
      linarith only [hf,min_le_left ((criticalRatio a-1)/2) (δ/2)]
    have hd : dist x (criticalRatio a) < δ := by
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx)]
      unfold x
      linarith only [min_le_right ((criticalRatio a-1)/2) (δ/2),hδ]
    have hz := hc hy hd
    have hz₀ : endpointRadius a t x = 0 := by
      rw [endpointRadius,largestD,if_neg (not_le.mpr hx),sub_self,mul_zero]
    rw [hz₀,Real.dist_eq,zero_sub,abs_neg,abs_of_pos he] at hz
    exact lt_irrefl _ hz
  intro hf
  have hh : Continuous (fun g : ℝ => 2*t*(min (g*baseD a) (railEnd a)-baseD a)) := by
    fun_prop
  exact hh.continuousOn.congr fun g hg => by rw [endpointRadius,largestD,if_pos (hf.trans hg)]

end CalibrationLaw

section EndpointWitness
variable {a : Range} (s : Instant a)

def endpoints (a : Range) : Buried.Train a :=
  ⟨[a.lo,a.hi],by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨le_rfl,a.valid⟩
    exact ⟨a.valid,le_rfl⟩⟩

theorem endpoint_reading : expected (endpoints a) s = ray s (baseD a) := by
  have h := train_sum s (endpoints a) (N:=2) rfl
  apply row_eq s
  · rw [h]
    simp [endpoints,Buried.powers,Buried.testSum,spreadScale,baseD]
    ring_nf
    simp
  simp [expected,endpoints,Buried.testSum,spreadScale,fraction_identity,add_comm]

theorem endpoint_sharpness (g : ℝ) (hg : 1 ≤ g) (P : FlowData) (ξ : ℝ) (ha : P.α≠0) :
    couldRead (endObservation s g hg) s P ξ (endpoints a) 0 0 := by
  apply (some_response (endObservation s g hg) s P (endpoints a) ξ ha (N:=2) rfl
    le_rfl le_rfl (by norm_num [endObservation])).mp
  rw [endpoint_reading]
  apply (blind_equiv (endObservation s g hg) s (ray_origin s)).mpr
  refine ⟨1,⟨le_rfl,hg⟩,?_⟩
  simp [endObservation,gap₁,rescale]

end EndpointWitness

end Kasumi.Interaction
#print axioms Kasumi.Interaction.replay_bound
#print axioms Kasumi.Interaction.replay_policy
#print axioms Kasumi.Interaction.twin_axes
#print axioms Kasumi.Interaction.twin_hint
#print axioms Kasumi.Interaction.twin_coordinates
#print axioms Kasumi.Interaction.twin_target
#print axioms Kasumi.Interaction.bound_runtime_log
#print axioms Kasumi.Interaction.runtime_scale
#print axioms Kasumi.Interaction.step_trial
#print axioms Kasumi.Interaction.check_shifts
#print axioms Kasumi.Interaction.one_image
#print axioms Kasumi.Interaction.one_cost
#print axioms Kasumi.Interaction.one_order
#print axioms Kasumi.Interaction.one_coordinates
#print axioms Kasumi.Interaction.one_projection
#print axioms Kasumi.Interaction.aligned_sum
#print axioms Kasumi.Interaction.aligned_rule
#print axioms Kasumi.Interaction.packed_test
#print axioms Kasumi.Interaction.balanced_test
#print axioms Kasumi.Interaction.twin_projection
#print axioms Kasumi.Interaction.returned_gain
#print axioms Kasumi.Interaction.adjustment_closed
#print axioms Kasumi.Interaction.drag_rounded
#print axioms Kasumi.Interaction.returned_real
#print axioms Kasumi.Interaction.checked_alpha
#print axioms Kasumi.Interaction.returned_certificate
#print axioms Kasumi.Interaction.returned_sharp
#print axioms Kasumi.Interaction.one_time
#print axioms Kasumi.Interaction.one_trial
#print axioms Kasumi.Interaction.known_gain
#print axioms Kasumi.Interaction.known_rounded
#print axioms Kasumi.Interaction.known_radius
#print axioms Kasumi.Interaction.one_target
#print axioms Kasumi.Interaction.known_real
#print axioms Kasumi.Interaction.one_support
#print axioms Kasumi.Interaction.known_certificate
#print axioms Kasumi.Interaction.known_sharp
#print axioms Kasumi.Interaction.projected_error
#print axioms Kasumi.Interaction.exact_twin_signed
#print axioms Kasumi.Interaction.exact_known_signed
#print axioms Kasumi.Interaction.reported_pressure_sets
#print axioms Kasumi.Interaction.reported_radii
#print axioms Kasumi.Interaction.limited_equiv
#print axioms Kasumi.Interaction.limited_projection
#print axioms Kasumi.Interaction.limited_limits
#print axioms Kasumi.Interaction.calibrated_cost
#print axioms Kasumi.Interaction.transition_minimax
#print axioms Kasumi.Interaction.calibration_jump
#print axioms Kasumi.Interaction.discontinuous_radius
#print axioms Kasumi.Interaction.baseD_pos
#print axioms Kasumi.Interaction.rate_between
#print axioms Kasumi.Interaction.ray_bounds
#print axioms Kasumi.Interaction.fraction_identity
#print axioms Kasumi.Interaction.rail_factor
#print axioms Kasumi.Interaction.rail_cut
#print axioms Kasumi.Interaction.mean_cut
#print axioms Kasumi.Interaction.on_ray
#print axioms Kasumi.Interaction.ray_fits
#print axioms Kasumi.Interaction.ray_origin
#print axioms Kasumi.Interaction.ray_scale
#print axioms Kasumi.Interaction.ray_possible
#print axioms Kasumi.Interaction.cutoff_least
#print axioms Kasumi.Interaction.exact_ray
#print axioms Kasumi.Interaction.ends_positive
#print axioms Kasumi.Interaction.divider_pos
#print axioms Kasumi.Interaction.end_closed
#print axioms Kasumi.Interaction.start_closed
#print axioms Kasumi.Interaction.ray_cap
#print axioms Kasumi.Interaction.cutoff_closed
#print axioms Kasumi.Interaction.ray_extremes
#print axioms Kasumi.Interaction.end_nonempty
#print axioms Kasumi.Interaction.end_radius
#print axioms Kasumi.Interaction.end_minimax
#print axioms Kasumi.Interaction.critical_test
#print axioms Kasumi.Interaction.threshold_value
#print axioms Kasumi.Interaction.calibration_classification
#print axioms Kasumi.Interaction.endpoint_reading
#print axioms Kasumi.Interaction.endpoint_sharpness
