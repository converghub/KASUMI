import ImpactDualSeparation
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The two coordinates of the price vector give a three-row Helly bound.
Extending weights by zero then gives a sparse dual test, including when the
original family has fewer than three rows. -/

namespace Kasumi.Impact.Envelope
open Finset

variable {ι : Type*} [Fintype ι]

/-- Each row defines an open half-plane intersected with the open positive
quadrant. Helly's theorem only requires feasibility on at most three rows. -/
theorem positive_helly (a b c : ι → ℝ) :
    (∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ i, 0 < c i + P * a i + T * b i) ↔
    ∀ s : Finset ι, s.card ≤ 3 →
      ∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ i ∈ s, 0 < c i + P * a i + T * b i := by
  constructor
  · rintro ⟨P, T, hP, hT, hf⟩ s _
    exact ⟨P, T, hP, hT, fun i _ => hf i⟩
  intro h
  by_cases hn : Nonempty ι
  · let F (i : ι) := (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ∩
        {p : ℝ × ℝ | -c i < p.1 * a i + p.2 * b i}
    have cv (i) : Convex ℝ (F i) := by
      refine ((convex_Ioi _).prod (convex_Ioi _)).inter (convex_halfSpace_gt ?_ _)
      constructor
      · intro x y
        simp only [Prod.fst_add, Prod.snd_add]
        ring
      · intro r x
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    obtain ⟨p, hp⟩ := Convex.helly_theorem' (s := univ) (F := F) (fun i _ => cv i)
      (fun s _ hs => by
        rw [Module.finrank_prod, Module.finrank_self] at hs
        obtain ⟨P, T, hP, hT, hf⟩ := h s hs
        refine ⟨(P, T), Set.mem_iInter₂.mpr fun i hi => ⟨⟨hP, hT⟩, ?_⟩⟩
        change -c i < P * a i + T * b i
        linarith only [hf i hi])
    have hf (i) : p ∈ F i := Set.mem_iInter₂.mp hp i (mem_univ i)
    obtain ⟨j⟩ := hn
    refine ⟨p.1, p.2, (hf j).1.1, (hf j).1.2, fun i => ?_⟩
    have hi : -c i < p.1 * a i + p.2 * b i := (hf i).2
    linarith only [hi]
  exact ⟨1, 1, zero_lt_one, zero_lt_one, fun i => (hn ⟨i⟩).elim⟩

/-- Exact test using probability weights supported on at most three indices.
Each subset may be certified with its own prices before applying Helly. -/
theorem positive_dual_sparse (a b c : ι → ℝ) :
    (∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ i, 0 < c i + P * a i + T * b i) ↔
    (∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∑ i, w i * a i) ≤ 0 → (∑ i, w i * b i) ≤ 0 →
      (univ.filter (fun i => 0 < w i)).card ≤ 3 → 0 < ∑ i, w i * c i) := by
  classical
  constructor
  · exact fun hp w hw hm ha hb _ => (positive_dual a b c).mp hp w hw hm ha hb
  intro h
  apply (positive_helly a b c).mpr
  intro s hs
  suffices ∃ P T : ℝ, 0 < P ∧ 0 < T ∧
      ∀ i : s, 0 < c i + P * a i + T * b i by
    obtain ⟨P, T, hP, hT, hf⟩ := this
    exact ⟨P, T, hP, hT, fun i hi => hf ⟨i, hi⟩⟩
  apply (positive_dual (fun i : s => a i) (fun i => b i) (fun i => c i)).mpr
  intro w hw hm ha hb
  let W (i : ι) := if hi : i ∈ s then w ⟨i, hi⟩ else 0
  have hw' (i) : 0 ≤ W i := by
    by_cases hi : i ∈ s
    · simpa only [W, dif_pos hi] using hw ⟨i, hi⟩
    simp [W, hi]
  have he (x : ι → ℝ) : (∑ i, W i * x i) = ∑ i : s, w i * x i := by
    rw [← sum_subset (subset_univ s) (f := fun i => W i * x i)
      (fun i _ hi => by simp [W, hi]), sum_subtype s (p := fun i => i ∈ s) (fun i => Iff.rfl)]
    exact sum_congr rfl fun i _ => by simp [W]
  have hm' : (∑ i, W i) = 1 := by simpa only [mul_one, hm] using he (fun _ => 1)
  have hs' : (univ.filter (fun i => 0 < W i)).card ≤ 3 := by
    apply le_trans _ hs
    apply card_le_card
    intro i hi
    by_contra hn
    have ht := (mem_filter.mp hi).2
    simp [W, hn] at ht
  rw [← he]
  exact h W hw' hm' (by rwa [he]) (by rwa [he]) hs'

/-- The support bound is sharp for arbitrary real rows. The three strict
inequalities demand P > 1, T > 1 and P + T < 2. Their equal-weight
combination has zero cost, yet every admissible pair has positive cost. -/
theorem positive_dual_three_needed :
    ∃ a b c : Fin 3 → ℝ,
      (∀ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        (∑ i, w i * a i) ≤ 0 → (∑ i, w i * b i) ≤ 0 →
        (univ.filter (fun i => 0 < w i)).card ≤ 2 → 0 < ∑ i, w i * c i) ∧
      ¬ (∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ i, 0 < c i + P * a i + T * b i) := by
  let a : Fin 3 → ℝ := ![1, 0, -1]
  let b : Fin 3 → ℝ := ![0, 1, -1]
  let c : Fin 3 → ℝ := ![-1, -1, 2]
  refine ⟨a, b, c, ?_, ?_⟩
  · intro w _ hm ha hb hs
    by_contra! hc
    simp [Fin.sum_univ_three, a, b, c] at hm ha hb hc
    have hp : ∀ i, 0 < w i := by
      intro i
      fin_cases i <;> simp <;> linarith only [hm, ha, hb, hc]
    simp [hp] at hs
  rintro ⟨P, T, _, _, hf⟩
  have hP : 0 < -1 + P * 1 + T * 0 := hf 0
  have hT : 0 < -1 + P * 0 + T * 1 := hf 1
  have hPT : 0 < 2 + P * (-1) + T * (-1) := hf 2
  linarith only [hP, hT, hPT]

end Kasumi.Impact.Envelope

#print axioms Kasumi.Impact.Envelope.positive_helly
#print axioms Kasumi.Impact.Envelope.positive_dual_sparse
#print axioms Kasumi.Impact.Envelope.positive_dual_three_needed
