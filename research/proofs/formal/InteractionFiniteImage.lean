import InteractionPacked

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

open BuriedFV (lower_admits upper_admits copies copied_sum)
variable {l h q r : ℝ} {k m N : ℕ}
variable (s : Instant a) {v : Channels} {d : ℝ}

def rowPair (d z : ℝ) : Channels := (z,spreadScale s*d-z)

theorem row_total (d z : ℝ) : together (rowPair s d z) = spreadScale s*d := by
  simp only [rowPair,together,add_sub_cancel]

theorem row_inverse (v : Channels) : rowPair s (excessOf s v) v.1 = v := by
  simp only [rowPair,recover_together,together,add_sub_cancel_left]

theorem row_eq {d z : ℝ} (ht : together v=spreadScale s*d) (hz : v.1=z) :
    v = rowPair s d z := by
  refine Prod.ext hz ?_
  rw [rowPair,←ht,←hz,together]
  simp only [add_sub_cancel_left]

theorem concentrated_high (h : admissibleRow a N k m d) :
    rowPair s d (highShare s k m d) ∈ imagePairs s N := by
  let T := packed k m h.2
  have hn : T.points.length=N := (packed_count _ _ h.2).trans h.1.symm
  refine (train_image s N).mpr ⟨T,hn,row_eq s ?_ ?_⟩
  · rw [train_sum s T hn,packed_pressure h,add_sub_cancel_left,spreadScale]
  simp only [T,highShare,expected,packed_sum,spreadScale]

theorem homogeneous_low (h : admissibleRow a N k m d) :
    rowPair s d (lowShare s N d) ∈ imagePairs s N := by
  have hp : 0 < N := by rw [h.1];omega
  let hr := mean_row h
  refine (train_image s N).mpr ⟨_,copies N hr,row_eq s ?_ ?_⟩
  · rw [train_sum s _ (copies N hr),Buried.powers,copied_sum,pow_one,spreadScale]
    have hn : (N:ℝ) ≠ 0 := by positivity
    field_simp
  simp only [lowShare,expected,copied_sum,spreadScale]

theorem lower_member (h : admissibleRow a N k m d) :
    lowShare s N d ≤ highShare s k m d := by
  let T := packed k m h.2
  have hn : T.points.length=N := (packed_count _ _ h.2).trans h.1.symm
  have hp : 0 < N := by rw [h.1];omega
  have hv := average_lower T (hn.symm ▸ hp)
  rw [mean_pressure T hn hp (packed_pressure h),hn,packed_sum] at hv
  exact mul_le_mul_of_nonneg_left hv (scale_positive s).le

theorem lower_pressure (T : Buried.Train a) (hn : T.points.length=N)
    (he : together (expected T s)=spreadScale s*d) :
    Buried.powers T.points 1 = N+d := by
  rw [train_sum s T hn] at he
  have h₀ := mul_left_cancel₀ (scale_positive s).ne' he
  linarith only [h₀]

theorem finite_image (hn : 0 < N) (ht : together v=spreadScale s*d) :
    v ∈ imagePairs s N ↔
      ∃ k m, admissibleRow a N k m d ∧ v.1 ∈ Icc (lowShare s N d) (highShare s k m d) := by
  constructor
  · intro hv
    obtain ⟨T,hT,rfl⟩ := (train_image s N).mp hv
    have he := lower_pressure s T hT ht
    have hpos : 0 < T.points.length := hT.symm ▸ hn
    obtain ⟨k,m,r,hr,hk,hs,hq⟩ := concentrate T.points T.valid hpos
    have hr' : r=remainderP a k m d := by
      rw [hT] at hk
      rw [hk] at he
      simp only [reducedTotal,id_eq,Nat.cast_add,Nat.cast_one] at hs he
      unfold remainderP fixedExcess
      linarith only [he,hs]
    subst r
    have hl := average_lower T hpos
    rw [mean_pressure T hT hn he,hT] at hl
    exact ⟨k,m,⟨hT.symm.trans hk,hr⟩,mul_le_mul_of_nonneg_left hl (scale_positive s).le,
      mul_le_mul_of_nonneg_left hq (scale_positive s).le⟩
  rintro ⟨k,m,h,hx⟩
  exact vertical_fill s (homogeneous_low s h) (concentrated_high s h)
    ((row_total s _ _).trans ht.symm) ((row_total s _ _).trans ht.symm) hx

end Kasumi.Interaction
#print axioms Kasumi.Interaction.row_total
#print axioms Kasumi.Interaction.row_inverse
#print axioms Kasumi.Interaction.row_eq
#print axioms Kasumi.Interaction.concentrated_high
#print axioms Kasumi.Interaction.homogeneous_low
#print axioms Kasumi.Interaction.lower_member
#print axioms Kasumi.Interaction.lower_pressure
#print axioms Kasumi.Interaction.finite_image
