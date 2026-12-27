import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Kasumi.ContactEnergy
theorem row (s : Finset ℕ) (w x : ℕ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, w i*x i)^2 ≤ ∑ i ∈ s, w i*(x i)^2 := by
  let m := ∑ i ∈ s, w i*x i
  have hc : 0 ≤ ∑ i ∈ s, w i*(x i-m)^2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have h : (∑ i ∈ s, w i*(x i-m)^2) =
      (∑ i ∈ s, w i*(x i)^2) - m*(2*m) + (∑ i ∈ s, w i)*m^2 := by
    calc
      _ = ∑ i ∈ s, (w i*(x i)^2 - w i*x i*(2*m) + w i*m^2) := by
        apply Finset.sum_congr rfl
        intros
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul]
  change m^2 ≤ _
  nlinarith only [hc, h, mul_le_mul_of_nonneg_right hs (sq_nonneg m)]

def D (A B s : ℝ) := s*A - s^2*B
def scale (A B W M : ℝ) :=
  let t := min (A/B) M
  if 0 < B ∧ W ≤ 0 ∧ A ≤ (t+1)*B then t else 1

theorem safe (A B W M : ℝ) (h : B ≤ A) (hm : 1 ≤ M) :
    let s := scale A B W M
    1 ≤ s ∧ s ≤ M ∧ 0 ≤ D A B s ∧ D A B s ≤ D A B 1 ∧
      s*W - D A B s ≤ max 0 W := by
  simp only [scale]
  split
  · rename_i ok
    obtain ⟨hb, hw, ht⟩ := ok
    let t := min (A/B) M
    have h1 : 1 ≤ t := le_min ((le_div_iff₀ hb).mpr (by simpa using h)) hm
    have h2 : t * B ≤ A := (le_div_iff₀ hb).mp (min_le_left _ _)
    have h3 : 0 ≤ D A B t := by
      unfold D
      nlinarith only [mul_nonneg (zero_le_one.trans h1) (sub_nonneg.mpr h2)]
    refine ⟨h1, min_le_right _ _, h3, ?_, ?_⟩
    · unfold D
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr ht)]
    · exact (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos
        (zero_le_one.trans h1) hw).trans h3)).trans (le_max_left _ _)
  · have hn : 0 ≤ D A B 1 := by simpa [D] using sub_nonneg.mpr h
    exact ⟨le_rfl, hm, hn, le_rfl, (sub_le_self _ hn).trans
      (by simpa only [one_mul] using le_max_right (0 : ℝ) W)⟩

def work (g e b : ℝ) :=
  let j := max 0 (b - g - e * min g 0)
  2*g*j + j^2

theorem correction (g e b : ℝ) (hb : 0 ≤ b) (he : 0 ≤ e) :
    let w₀ := -(1-e^2) * (min g 0)^2
    0 ≤ work g e b - w₀ ∧
    work g e b - w₀ ≤ b^2 - 2*e*b*min g 0 ∧
    (1-e^2)*work g e b ≤ b^2 := by
  simp only [work]
  rcases le_total g 0 with hg | hg
  · have hp := mul_nonpos_of_nonneg_of_nonpos he hg
    rw [min_eq_left hg, max_eq_right (show 0 ≤ b - g - e*g by linarith)]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith only [sq_nonneg b, mul_nonpos_of_nonneg_of_nonpos hb hp]
    · exact le_of_eq (by ring)
    · nlinarith only [sq_nonneg (e*b + (1-e^2)*g)]
  · rw [min_eq_right hg, mul_zero, sub_zero]
    rcases le_total g b with ht | ht
    · rw [max_eq_right (sub_nonneg.mpr ht)]
      have hs : 0 ≤ b^2-g^2 := by nlinarith
      refine ⟨?_, ?_, ?_⟩
      · nlinarith only [hs]
      · nlinarith only [sq_nonneg g]
      · nlinarith only [sq_nonneg g, mul_nonneg (sq_nonneg e) hs]
    · rw [max_eq_left (sub_nonpos.mpr ht)]
      simp [sq_nonneg]

theorem tetrahedron :
    D (8/3) (16/9) 1 = 8/9 ∧
    scale (8/3) (16/9) 0 3 = 3/2 ∧ D (8/3) (16/9) (3/2) = 0 := by
  norm_num [D, scale, min_def]

end Kasumi.ContactEnergy
#print axioms Kasumi.ContactEnergy.row
#print axioms Kasumi.ContactEnergy.safe
#print axioms Kasumi.ContactEnergy.correction
#print axioms Kasumi.ContactEnergy.tetrahedron
