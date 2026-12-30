import ImpactPriceCircuits

/-! Complete planar feasibility criterion. Work first with unrestricted
prices. The normalization of the separating functional then requires just
one extra direction. Helly's theorem reduces each feasibility question to
three rows, including whichever sign constraints occur in that subfamily. -/

namespace Kasumi.Impact.Envelope.Price
open Finset

variable {ι : Type*} {a b c : ι → ℝ}

/-- Apply the appropriate test to the positive support of the dependence. -/
theorem support_cost (h : Checks a b c) {s : Finset ι} (hs : s.card ≤ 3)
    (hn : s.Nonempty) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    (ha : (∑ i ∈ s, w i * a i) = 0) (hb : (∑ i ∈ s, w i * b i) = 0) :
    0 < ∑ i ∈ s, w i * c i := by
  classical
  have hp := card_pos.mpr hn
  have hc : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases hc with he | he | he
  · obtain ⟨i,rfl⟩ := card_eq_one.mp he
    rw [sum_singleton] at ha hb ⊢
    have hi := hw i (mem_singleton_self i)
    exact mul_pos hi (h.1 i ((mul_eq_zero.mp ha).resolve_left hi.ne')
      ((mul_eq_zero.mp hb).resolve_left hi.ne'))
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp he
    rw [sum_insert (by simp [hij]), sum_singleton] at ha hb ⊢
    exact pair_cost h (hw i (by simp)) (hw j (by simp)) ha hb
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp he
  rw [sum_insert (by simp [hij, hik]), sum_insert (by simp [hjk]), sum_singleton,
    ← add_assoc] at ha hb ⊢
  exact triple_cost h (hw i (by simp)) (hw j (by simp)) (hw k (by simp)) ha hb

variable [Fintype ι]

/-- Positive cost on all nontrivial nonnegative zero-slope combinations
yields a separating pair with no sign restriction on either price. -/
theorem prices_of_cost (a b c : ι → ℝ)
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → 0 < (∑ i, w i) →
      (∑ i, w i * a i) = 0 → (∑ i, w i * b i) = 0 → 0 < ∑ i, w i * c i) :
    ∃ P T : ℝ, ∀ i, 0 < c i + P * a i + T * b i := by
  let v : Option ι → ℝ × ℝ × ℝ
    | none => (0, 0, 1)
    | some i => (a i, b i, c i)
  have hn (w : Option ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : (∑ i, w i) = 1) :
      (∑ i, w i • v i) ≠ 0 := by
    intro he
    rw [Fintype.sum_option] at he hm
    have ha : (∑ i, w (some i) * a i) = 0 := by
      simpa [v, Prod.fst_sum] using congrArg Prod.fst he
    have hb : (∑ i, w (some i) * b i) = 0 := by
      simpa [v, Prod.fst_sum, Prod.snd_sum] using congrArg (fun x => x.2.1) he
    have hc : w none + (∑ i, w (some i) * c i) = 0 := by
      simpa [v, Prod.snd_sum] using congrArg (fun x => x.2.2) he
    rcases (sum_nonneg (s := univ) (fun i _ => hw (some i))).eq_or_lt with hz | hp
    · have hz' := (sum_eq_zero_iff_of_nonneg (fun i _ => hw (some i))).mp hz.symm
      have ht (i) := hz' i (mem_univ i)
      simp only [ht, zero_mul, sum_const_zero, add_zero] at hc hm
      linarith only [hc, hm]
    exact (add_pos_of_nonneg_of_pos (hw none)
      (h (fun i => w (some i)) (fun i => hw (some i)) hp ha hb)).ne' hc
  obtain ⟨f,hf⟩ := separate_rows v hn
  have hz : 0 < f (0, 0, 1) := hf none
  refine ⟨f (1, 0, 0) / f (0, 0, 1), f (0, 1, 0) / f (0, 0, 1), fun i => ?_⟩
  have hi : 0 < f (a i, b i, c i) / f (0, 0, 1) := div_pos (hf (some i)) hz
  have hv : (a i, b i, c i) = a i • ((1, 0, 0) : ℝ × ℝ × ℝ) +
      b i • ((0, 1, 0) : ℝ × ℝ × ℝ) + c i • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul] at hi
  simp only [smul_eq_mul, add_div, mul_div_assoc, div_self hz.ne', mul_one] at hi
  linarith only [hi]

theorem small_prices (h : Checks a b c) (hs : Fintype.card ι ≤ 3) :
    ∃ P T : ℝ, ∀ i, 0 < c i + P * a i + T * b i := by
  apply prices_of_cost
  intro w hw hm ha hb
  let s := univ.filter fun i => 0 < w i
  have he (x : ι → ℝ) : (∑ i ∈ s, w i * x i) = ∑ i, w i * x i :=
    sum_filter_of_ne fun i _ hi => (hw i).lt_of_ne
      fun hz => hi (by rw [← hz, zero_mul])
  obtain ⟨i,hi,hwi⟩ := exists_ne_zero_of_sum_ne_zero hm.ne'
  have hn : s.Nonempty := ⟨i, mem_filter.mpr ⟨hi, (hw i).lt_of_ne hwi.symm⟩⟩
  rw [← he]
  exact support_cost h (le_trans (card_le_univ s) hs) hn w (fun _ hj => (mem_filter.mp hj).2)
    ((he a).trans ha) ((he b).trans hb)

/-- Exact one-, two- and three-row criterion in the full price plane. -/
theorem free_iff (a b c : ι → ℝ) :
    (∃ P T : ℝ, ∀ i, 0 < c i + P * a i + T * b i) ↔ Checks a b c := by
  constructor
  · rintro ⟨P,T,h⟩
    exact checks_of_prices h
  intro h
  let F (i : ι) := {p : ℝ × ℝ | -c i < p.1 * a i + p.2 * b i}
  have cv (i) : Convex ℝ (F i) := by
    apply convex_halfSpace_gt
    constructor
    · intro x y
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    · intro r x
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  obtain ⟨p,hp⟩ := Convex.helly_theorem' (s := univ) (F := F) (fun i _ => cv i)
    (fun s _ hs => by
      rw [Module.finrank_prod, Module.finrank_self] at hs
      have ht : Checks (fun i : s => a i) (fun i => b i) (fun i => c i) :=
        ⟨fun i => h.1 i, fun i j => h.2.1 i j, fun i j k => h.2.2 i j k⟩
      obtain ⟨P,T,hf⟩ := small_prices ht (by rw [Fintype.card_coe]; exact hs)
      refine ⟨(P,T), Set.mem_iInter₂.mpr fun i hi => ?_⟩
      change -c i < P * a i + T * b i
      have hh : 0 < c i + P * a i + T * b i := hf ⟨i,hi⟩
      linarith only [hh])
  refine ⟨p.1, p.2, fun i => ?_⟩
  have hi : -c i < p.1 * a i + p.2 * b i := Set.mem_iInter₂.mp hp i (mem_univ i)
  linarith only [hi]

end Kasumi.Impact.Envelope.Price

#print axioms Kasumi.Impact.Envelope.Price.support_cost
#print axioms Kasumi.Impact.Envelope.Price.prices_of_cost
#print axioms Kasumi.Impact.Envelope.Price.small_prices
#print axioms Kasumi.Impact.Envelope.Price.free_iff
