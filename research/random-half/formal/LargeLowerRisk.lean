import LargeLowerAdaptive

/-! Three fixed-total populations. Only the exception weights are charged.
The population labels can occur at any number of physical locations. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

variable {I V E Ω : Type} [DecidableEq I] [Fintype I]
  [DecidableEq V] [Fintype E] [Fintype Ω]
  {G : Net V E} {B : Finset V} {p q k : ℕ} {C F D δ : ℝ} {r : Finset I → V → ℝ}

def Plate (G : Net V E) (B : Finset V) (r : Finset I → V → ℝ) (p : ℕ) (F δ : ℝ) :=
  ∃ bill : Finset I → ℝ, mass univ p bill ≤ (Fintype.card I).choose p * δ ∧
    ∀ A : Finset I, A.card = p → 0 ≤ bill A ∧
      (bill A < 1 → total B (r A) = F ∧ Input G (r A))

omit [DecidableEq I] in
theorem plate_cost (h : Plate G B r p F δ) (hF : |F| ≤ C) (hD : D ≤ 2*C)
    (μ : Ω → ℝ) (g : Ω → (V → ℝ) → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (he : ∀ x, Input G x → (∑ i, μ i * loss B (g i) x) ≤ D) :
    (∑ i, μ i * mass univ p (fun A => |F - clip C (g i (r A))|)) ≤
      (Fintype.card I).choose p * (D + (2*C-D)*δ) := by
  obtain ⟨bill,hb,h⟩ := h
  have hx (A : Finset I) (hA : A ∈ powersetCard p univ) :
      ∑ i, μ i * |F - clip C (g i (r A))| ≤ D + (2*C-D)*bill A := by
    obtain ⟨hn,hi⟩ := h A (mem_powersetCard.mp hA).2
    rcases lt_or_ge (bill A) 1 with h'|h'
    · obtain ⟨ht,hr⟩ := hi h'
      refine le_trans ?_ (le_add_of_le_of_nonneg (he _ hr) (mul_nonneg (sub_nonneg.mpr hD) hn))
      apply sum_le_sum
      intro i _
      unfold loss
      rw [ht]
      exact mul_le_mul_of_nonneg_left (clip_loss hF _) (hμ i)
    calc
      _ ≤ ∑ i, μ i * (2*C) := by
        apply sum_le_sum
        intro i _
        refine mul_le_mul_of_nonneg_left ?_ (hμ i)
        exact (abs_sub _ _).trans ((add_le_add hF
          (clip_bound ((abs_nonneg _).trans hF) _)).trans_eq (two_mul _).symm)
      _ ≤ _ := by
        rw [← sum_mul,h1,one_mul]
        linarith only [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hD)]
  unfold mass at *
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum hx).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hD)]

theorem slice_risk (h : RandomCan G B k D) (hC : 0 ≤ C) (hD : D ≤ 2*C)
    (hr : OneSign r) (hn : Fintype.card I = p+q) (hp : k ≤ p) (hq : k ≤ q)
    {o : ℕ} (ho : k ≤ o)
    (ha : Plate G B r p C δ) (hb : Plate G B r q (-C) δ) (hm : Plate G B r o 0 δ)
    (u v : ℕ) :
    (overlap (p+q) p q o k u v : ℝ)*C ≤ volume (p+q) p q o u v * (D+(2*C-D)*δ) := by
  obtain ⟨Ω,io,μ,g,hμ,h1,hg,he⟩ := h
  have hA := plate_cost ha (abs_of_nonneg hC).le hD μ g hμ h1 he
  have hB := plate_cost hb (by rw [abs_neg]; exact (abs_of_nonneg hC).le) hD μ g hμ h1 he
  have hM := plate_cost hm (by rwa [abs_zero]) hD μ g hμ h1 he
  have ht := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (slice_tree univ (by rw [card_univ,hn]; omega) hp hq ho ((hg i).map (clip C)) hr hC u v) (hμ i)
  simp only [card_univ,hn,mul_add (μ _),sum_add_distrib,← sum_mul,h1,one_mul,
    mul_left_comm (μ _) (u:ℝ),mul_left_comm (μ _) (v:ℝ),← mul_sum] at ht
  rw [hn] at hA hB hM
  unfold volume
  push_cast
  linarith only [ht,mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg u),
    mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg u),
    mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg v)]

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.slice_risk
