import HermiteSegment

noncomputable section
namespace Kasumi.Buried.Hermite
open scoped ComplexConjugate
variable {N : ℕ} {a : Range} {s ε : ℝ} {P R : ℕ → ℝ} {ps : List ℝ}
open SlipShock (I)
variable {A : Train a} (D : ℝ) (b : ℝ → ℝ) (y α : ℝ)
  (hn : 0 < N) (hs : 0 ≤ s)
variable {c d : ℝ} (h₀ : R 0=4*N)
variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) {t : ℝ}
  (ht : t ∈ Set.Icc 0 (window a)) (hn₂ : 2 ≤ N)

theorem inv_positive (n : ℕ) (ps : List ℝ) (hv : ∀ p ∈ ps, Admits a p) (hl : ps.length=n)
    (hn : 0 < n) : 0 < testSum ps invPressure := by
  cases ps with
  | nil => simp at hl; omega
  | cons p xs =>
    have hp : 0 < p+3 := by linarith only [strong (hv p List.mem_cons_self)]
    have hu := (inv_bounds xs (fun q hq => strong (hv q (List.mem_cons_of_mem p hq)))).1
    exact add_pos_of_pos_of_nonneg (show 0 < 1/(p+3) by positivity) hu

theorem coeff_pos (hA : A.points.length=N) (hN : 0 < N) :
    0 < coeffs A.points (N-1) := by
  have hi : 0 < Extremal.inverse A := inv_positive N A.points A.valid hA hN
  have hx := mul_pos hi (product_pos A)
  rw [inverse_times,hA] at hx
  cases N with
  | zero => omega
  | succ n => exact hx

theorem positive_factor (h : Slice a N s ε R c) (hn : 0 < N) :
    0 < computed a N s R (N-1) := by
  obtain ⟨B,hB,he⟩ := (feasible_iff hn (monic _ _ (origin N _) hn)).mp h.2.2
  have hp := coeff_pos hB hn
  rw [he,fixed _ _ _ (by omega)] at hp
  exact hp

theorem decreasing {l u : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (hp : 0 ≤ numerator a N s t R) :
    heat a N s t R u ≤ heat a N s t R l :=
  add_le_add_left (div_le_div_of_nonneg_left hp hl hu) _

theorem heat_span {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    heat a N s t R l-heat a N s t R u =
      numerator a N s t R*(u-l)/(l*u) := by
  unfold heat
  field_simp
  ring

theorem combined {l u : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (hp : 0 ≤ numerator a N s t R) (q : ℝ) :
    (∃ x ∈ Set.Icc l u, q=heat a N s t R x) ↔
      q ∈ Set.Icc (heat a N s t R u) (heat a N s t R l) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨decreasing (hl.trans_le hx.1) hx.2 hp,decreasing hl hx.1 hp⟩
  intro hq
  have hf : ContinuousOn (heat a N s t R) (Set.Icc l u) :=
    continuousOn_const.add (continuousOn_const.div continuousOn_id fun _ hx => (hl.trans_le hx.1).ne')
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hu hf hq
  exact ⟨x,hx,he.symm⟩

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.inv_positive
#print axioms Kasumi.Buried.Hermite.coeff_pos
#print axioms Kasumi.Buried.Hermite.positive_factor
#print axioms Kasumi.Buried.Hermite.decreasing
#print axioms Kasumi.Buried.Hermite.heat_span
#print axioms Kasumi.Buried.Hermite.combined
