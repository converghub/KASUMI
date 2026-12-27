import MomentReflection

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

theorem complement (hn : 2≤N) (hp : Pair N S T) (x : ℝ) :
    truncated S T N x+(-1:ℝ)^N*truncated (reflected S) (reflected T) N (flip a x) =
      orientation S T N := by
  have h := shifted_sign hp x
  rw [←half_lines S x (by omega),←half_lines T x (by omega)] at h
  unfold truncated orientation
  linarith only [h]

theorem mirror (hn : 2≤N) (hp : Pair N S T) :
    ∃ U V : Train a, Pair N U V ∧ orientation U V N=orientation S T N ∧
    mean U=flip a (mean S) ∧
    ∀ s, truncated S T N s+truncated U V N (flip a s)=orientation S T N := by
  have hq := flip_pair hp
  have hv (s : ℝ) := complement hn hp s
  have he : |(-1:ℝ)^N|=1 := by simp
  rcases eq_or_eq_neg_of_abs_eq he with h|h
  · refine ⟨_,_,hq,?_,flip_mean (by rw [hp.left];omega),?_⟩
    · rw [orientation,flip_gap hp,h,one_mul]
    intro s
    simpa only [h,one_mul] using hv s
  refine ⟨_,_,swapped hq,?_,?_,?_⟩
  · rw [orientation,show lastGap N (reflected T) (reflected S) =
        -lastGap N (reflected S) (reflected T) from (neg_sub _ _).symm,flip_gap hp,h]
    ring
  · rw [flip_mean (by rw [hp.right];omega),same_mean hn hp]
  intro s
  have ht := hv s
  rw [h] at ht
  unfold truncated at ht ⊢
  linarith only [ht]

theorem as_gap (hn : 2≤N) (hp : Pair N S T) (he : 0≤orientation S T N) :
    |lastGap N S T|=orientation S T N :=
  (oriented hn hp ((signed_equiv hn hp).2.mp he)).symm

theorem lower_mean (hn : 2≤N) (hp : Pair N S T)
    (hl : b.lo=a.lo) (hh : b.hi≤a.hi) (hm : |lastGap N S T|=amplitude b N) :
    midpoint b ≤ mean S := by
  rcases le_total (inverse T) (inverse S) with he|he
  · exact nonnegative_displacement hn hp he hl hh rfl le_rfl hm
  rw [same_mean hn hp]
  exact nonnegative_displacement hn (swapped hp) he hl hh rfl le_rfl
    ((abs_sub_comm _ _).trans hm)

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.complement
#print axioms Kasumi.Buried.Moment.mirror
#print axioms Kasumi.Buried.Moment.as_gap
#print axioms Kasumi.Buried.Moment.lower_mean
