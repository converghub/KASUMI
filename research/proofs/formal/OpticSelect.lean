import OpticSwitch

/-! The best centered sensor exists among all natural powers. The only possible tie is the next degree at its exact switching pressure. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}

structure First (N : ℕ) (x : ℝ) (k : ℕ) : Prop where
  start : N≤k
  past : ∀ j, N≤j → j<k → (breakAt N j:ℝ)<x
  reached : x≤(breakAt N k:ℝ)

theorem hits (hn : 0<N) (hx : 0<x) (hx' : x<1) :
    ∃ k, N≤k ∧ x≤(breakAt N k:ℝ) := by
  by_contra! he
  have hp := seen hn le_rfl hx
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (show 0<visibility N N x/(2*(N:ℝ)) by positivity) hx'
  have h₁ := climbed hn le_rfl (by omega : N≤N+k) hx (fun j hj _ => he j hj)
  have h₂ := pow_le_pow_of_le_one hx.le hx'.le (by omega : k≤N+k)
  have hh := (h₁.trans (budget N (N+k) hx.le)).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [lt_div_iff₀ (by positivity)] at hk
  linarith only [hh,hk]

theorem selected (hn : 0<N) (hx : 0<x) (hx' : x<1) : ∃ k, First N x k := by
  classical
  have he := hits hn hx hx'
  exact ⟨Nat.find he,(Nat.find_spec he).1,fun j hj h =>
    lt_of_not_ge (fun h₁ => Nat.find_min he h ⟨hj,h₁⟩),(Nat.find_spec he).2⟩

theorem strongest (hn : 2≤N) (hx : 0<x) (h : First N x k) (i : ℕ) :
    visibility N i x≤visibility N k x := by
  rcases lt_or_ge i N with hi|hi
  · have he : visibility N i x=0 := by rw [visibility,vanishes hi,Nat.cast_zero,zero_mul]
    rw [he];exact (seen (by omega) h.start hx).le
  rcases le_total i k with hh|hh
  · exact climbed (by omega) hi hh hx h.past
  exact levelled hn h.start hh hx h.reached

theorem all_degrees (hn : 2≤N) (hx : 0<x) (h : First N x k) (i : ℕ) :
    visibility N i x=visibility N k x ↔
      i=k ∨ i=k+1 ∧ x=(breakAt N k:ℝ) := by
  have h₀ : 0<N := by omega
  constructor
  · intro he
    have hi : N≤ i := by
      by_contra! ht
      rw [visibility,vanishes ht,Nat.cast_zero,zero_mul] at he
      exact (seen h₀ h.start hx).ne he
    rcases lt_trichotomy i k with hh|hh|hh
    · have h' := (declining h₀ hi hx).mp ((strongest hn hx h (i+1)).trans_eq he.symm)
      exact (not_le.mpr (h.past i hi hh) h').elim
    · exact Or.inl hh
    have h₁ := h.start
    have h' := (growing h₀ (by omega : N≤ i-1) hx).mp (by
      rw [Nat.sub_add_cancel (by omega : 1≤ i)]
      exact (strongest hn hx h (i-1)).trans_eq he.symm)
    have ht : i=k+1 := by
      by_cases hn' : i=k+1
      · exact hn'
      have hv : (breakAt N k:ℝ)<breakAt N (i-1) := by
        exact_mod_cast increasing hn h₁ (show k< i-1 by omega)
      exact ((not_lt.mpr (h'.trans h.reached)) hv).elim
    rw [ht,Nat.add_sub_cancel] at h'
    exact Or.inr ⟨ht,h.reached.antisymm h'⟩
  rintro (rfl|⟨rfl,ht⟩)
  · rfl
  exact le_antisymm (strongest hn hx h _) ((growing h₀ h.start hx).mpr ht.ge)

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.hits
#print axioms Kasumi.Buried.Moment.Higher.Optic.selected
#print axioms Kasumi.Buried.Moment.Higher.Optic.strongest
#print axioms Kasumi.Buried.Moment.Higher.Optic.all_degrees
