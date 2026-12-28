import DeepFloorWeightedTree
import DeepFloorVariance
import ExtraLowerBarrier

noncomputable section
namespace Kasumi.Grid.Deep
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Extra.Multi Large.Cert
variable {I V E Ω : Type} [DecidableEq I] [Fintype I]
  [DecidableEq V] [Fintype E] [Fintype Ω]
  {G : Net V E} {B : Finset V} {p q k m : ℕ} {C F D δ u v J L : ℝ} {r : Finset I → V → ℝ}
  {f : I → ℝ} {b : ℝ} {s : Book}


def Slab (G : Net V E) (B : Finset V) (r : Finset I → V → ℝ) (p : ℕ)
    (f : I → ℝ) (b δ : ℝ) :=
  ∃ bill : Finset I → ℝ, mass univ p bill ≤ (Fintype.card I).choose p * δ ∧
    ∀ A : Finset I, A.card = p → 0 ≤ bill A ∧
      (bill A < 1 → Kasumi.total B (r A) = reading f b A ∧ Input G (r A))

/-- A uniform bound on the row-wise mean cost for loss beyond the nominal cap. -/
def Tail (p : ℕ) (f : I → ℝ) (b F J L : ℝ) :=
  ∃ z : Finset I → ℝ, mass univ p z ≤ (Fintype.card I).choose p * L ∧
    ∀ A : Finset I, A.card = p → 0 ≤ z A ∧ |reading f b A| ≤ |F|+J+z A

theorem clip_error {u z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z)
    (hu : |u| ≤ C+z) (x : ℝ) : |u - clip C x| ≤ |u - x| + z := by
  obtain ⟨hn,hp⟩ := abs_le.mp hu
  rw [abs_le]
  unfold clip
  rcases le_total C x with h|h
  · rw [min_eq_left h,max_eq_right (by linarith only [hC] : -C ≤ C)]
    constructor <;> linarith only [hz,hp,h,neg_le_abs (u-x),abs_nonneg (u-x)]
  rw [min_eq_right h]
  rcases le_total (-C) x with h'|h'
  · rw [max_eq_right h']
    exact abs_le.mp (le_add_of_nonneg_right hz)
  rw [max_eq_left h']
  constructor <;> linarith only [hz,hn,h',le_abs_self (u-x),abs_nonneg (u-x)]

omit [DecidableEq I] in
theorem slab_cost (h : Slab G B r p f b δ) (hz : Tail p f b F J L)
    (hJ : 0 ≤ J) (hF : |F|+J ≤ C) (hD : D ≤ C)
    (μ : Ω → ℝ) (g : Ω → (V → ℝ) → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (he : ∀ x, Input G x → (∑ i, μ i * loss B (g i) x) ≤ D) :
    (∑ i, μ i * mass univ p (fun A => |reading f b A - clip C (g i (r A))|)) ≤
      (Fintype.card I).choose p * (D + (|F|+J+C-D)*δ + L) := by
  obtain ⟨bill,hb,h⟩ := h
  obtain ⟨z,hz,hz'⟩ := hz
  have hC := (add_nonneg (abs_nonneg _) hJ).trans hF
  have hD' : 0 ≤ |F|+J+C-D := by linarith only [abs_nonneg F,hJ,hD]
  have hx (A : Finset I) (hA : A ∈ powersetCard p univ) :
      ∑ i, μ i * |reading f b A - clip C (g i (r A))| ≤
        D + (|F|+J+C-D)*bill A + z A := by
    obtain ⟨hn,hi⟩ := h A (mem_powersetCard.mp hA).2
    obtain ⟨h0,hu⟩ := hz' A (mem_powersetCard.mp hA).2
    rcases lt_or_ge (bill A) 1 with h'|h'
    · obtain ⟨ht,hr⟩ := hi h'
      calc
        _ ≤ ∑ i, μ i * (loss B (g i) (r A) + z A) := by
          apply sum_le_sum
          intro i _
          unfold loss
          rw [ht]
          exact mul_le_mul_of_nonneg_left
            (clip_error hC h0 (hu.trans (add_le_add_right hF _)) _) (hμ i)
        _ ≤ _ := by
          simp only [mul_add,sum_add_distrib,← sum_mul,h1,one_mul]
          exact add_le_add_right ((he _ hr).trans
            (le_add_of_nonneg_right (mul_nonneg hD' hn))) _
    calc
      _ ≤ ∑ i, μ i * (|F|+J+z A + C) := by
        apply sum_le_sum
        intro i _
        refine mul_le_mul_of_nonneg_left ?_ (hμ i)
        exact (abs_sub _ _).trans (add_le_add hu (clip_bound hC _))
      _ ≤ _ := by
        rw [← sum_mul,h1,one_mul]
        linarith only [mul_le_mul_of_nonneg_left h' hD']
  unfold mass at *
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum hx).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hb hD',hz]

end Kasumi.Grid.Deep
#print axioms Kasumi.Grid.Deep.slab_cost
