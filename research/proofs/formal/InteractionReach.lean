import InteractionInterpolation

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

variable (T : Buried.Train a) (s : Instant a)
open BuriedFV (lower_admits upper_admits)

theorem fraction_of {d L : ℝ} (hd : 0 ≤ d) (hu : d ≤ L) :
    ∃ b ∈ Icc (0:ℝ) 1, b*L = d := by
  rcases (hd.trans hu).eq_or_lt with he|he
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [zero_mul]; linarith only [he,hd,hu]⟩
  exact ⟨d/L,⟨div_nonneg hd he.le,(div_le_iff₀ he).mpr (by rwa [one_mul])⟩,div_mul_cancel₀ _ he.ne'⟩

theorem tone_down {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    expected (tilt T hb (lower_admits a)) s ≤ expected T s := by
  have hh (p : ℝ) (hp : Admits a p) := pair_order
    (interp_admits hb hp (lower_admits a)) hp (interp_between hb hp.1).2.2.2
  have hl := mul_nonneg (by norm_num : (0:ℝ)≤4) (Buried.lag_pos a s.property.1).le
  simp only [expected,mapped_sum]
  exact ⟨mul_le_mul_of_nonneg_left (compare_sums T _ _ (fun p hp => (hh p hp).1)) hl,
    mul_le_mul_of_nonneg_left (compare_sums T _ _ (fun p hp => (hh p hp).2)) hl⟩

theorem tone_up {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    expected T s ≤ expected (tilt T hb (upper_admits a)) s := by
  have hh (p : ℝ) (hp : Admits a p) := pair_order hp
    (interp_admits hb hp (upper_admits a)) (interp_between hb hp.2).1
  have hl := mul_nonneg (by norm_num : (0:ℝ)≤4) (Buried.lag_pos a s.property.1).le
  simp only [expected,mapped_sum]
  exact ⟨mul_le_mul_of_nonneg_left (compare_sums T _ _ (fun p hp => (hh p hp).1)) hl,
    mul_le_mul_of_nonneg_left (compare_sums T _ _ (fun p hp => (hh p hp).2)) hl⟩

theorem attain_down {d : ℝ} (hd : 0 ≤ d)
    (hl : d ≤ together (expected T s)-together (lowPair a T.points.length s)) :
    ∃ V : Buried.Train a, V.points.length=T.points.length ∧
      gap₁ (expected T s) (expected V s) = d ∧ together (expected V s)=together (expected T s)-d := by
  obtain ⟨b,hb,he⟩ := fraction_of hd hl
  let V := tilt T hb (lower_admits a)
  have hh : together (expected V s)=together (expected T s)-d := by
    rw [show V=tilt T hb (lower_admits a) from rfl,tilt_sum]
    unfold lowPair at he
    linear_combination -he
  refine ⟨V,tilt_count _ _ _,?_,hh⟩
  rw [gap_symm,gap_order (tone_down T s hb),hh,sub_sub_cancel]

theorem attain_up {d : ℝ} (hd : 0 ≤ d)
    (hl : d ≤ together (highPair a T.points.length s)-together (expected T s)) :
    ∃ V : Buried.Train a, V.points.length=T.points.length ∧
      gap₁ (expected T s) (expected V s) = d ∧ together (expected V s)=together (expected T s)+d := by
  obtain ⟨b,hb,he⟩ := fraction_of hd hl
  let V := tilt T hb (upper_admits a)
  have hh : together (expected V s)=together (expected T s)+d := by
    rw [show V=tilt T hb (upper_admits a) from rfl,tilt_sum]
    unfold highPair at he
    linear_combination he
  refine ⟨V,tilt_count _ _ _,?_,hh⟩
  rw [gap_order (tone_up T s hb),hh,add_sub_cancel_left]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.fraction_of
#print axioms Kasumi.Interaction.tone_down
#print axioms Kasumi.Interaction.tone_up
#print axioms Kasumi.Interaction.attain_down
#print axioms Kasumi.Interaction.attain_up
