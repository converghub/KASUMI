import Minimax

/-! A simultaneous cap on face errors and on all cell divergences.
A read can replace the cell cap ρ by the reporting tolerance ε. -/
noncomputable section
namespace Kasumi
open OrderLaw.Oracle (Reads path reads_on)

variable {V E : Type} [DecidableEq V] [Fintype E]

def Capped (G : Net V E) (A : Finset V) (ε ρ : ℝ) (k : ℕ) (D : ℝ) : Prop :=
  ∃ alg : (V → ℝ) → ℝ, Reads k alg ∧
    ∀ f z, Report G (fun _ => ε) f z → (∀ i, |div G f i| ≤ ρ) →
      |total A (div G f) - alg z| ≤ D

def toll (ε ρ : ℝ) (k d : ℕ) : ℝ := (↑(min k d) : ℝ)*ε + (↑(d-k) : ℝ)*ρ

theorem toll_mono {ε ρ : ℝ} (he : 0 ≤ ε) (hr : ε ≤ ρ) (k : ℕ) :
    Monotone (toll ε ρ k) := by
  intro a b hab
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_min le_rfl hab)) he)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hab k)) (he.trans hr))

private def rate (S : Finset V) (ε ρ : ℝ) (i : V) : ℝ := if i ∈ S then ε else ρ

private theorem sum_rate (T S : Finset V) (ε ρ : ℝ) :
    ∑ i ∈ T, rate S ε ρ i = (T.card : ℝ)*ρ - ((T ∩ S).card : ℝ)*(ρ-ε) := by
  have h (i : V) : rate S ε ρ i = ρ - (if i ∈ S then ρ - ε else 0) := by
    unfold rate
    split <;> ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem _ S (fun _ => ρ - ε),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

private theorem toll_affine (ε ρ : ℝ) (k d : ℕ) :
    toll ε ρ k d = (d : ℝ)*ρ - (↑(min k d) : ℝ)*(ρ-ε) := by
  have h : (↑(min k d) : ℝ) + (↑(d-k) : ℝ) = d := by
    rw [← Nat.cast_add, show min k d + (d-k) = d by omega]
  unfold toll
  conv_rhs => lhs; lhs; rw [← h]
  ring

/-- With uniform cell caps, the order of the k reads cannot improve
on reading any min(k,d) cells of an optimal cut's difference set. -/
theorem capped_iff [Fintype V] {G : Net V E} {A : Finset V} {ε ρ D : ℝ} {k : ℕ}
    (he : 0 ≤ ε) (hr : ε ≤ ρ) :
    Capped G A ε ρ k D ↔ ∃ B, cut G B + toll ε ρ k (diff A B).card ≤ D := by
  constructor
  · rintro ⟨alg,ha,h⟩
    obtain ⟨S,hs,hp⟩ := path ha 0
    have hnonneg (i : V) : 0 ≤ rate S ε ρ i := by
      unfold rate
      split
      · exact he
      · exact he.trans hr
    obtain ⟨B,f,_,hf,hbound,hval⟩ := blind_flux G A Finset.univ (rate S ε ρ) hnonneg
    have hsmall (i : V) (hi : i ∈ S) : |div G f i| ≤ ε := by
      simpa [rate,hi] using hbound i (Finset.mem_univ _)
    have hcap (i : V) : |div G f i| ≤ ρ := by
      apply (hbound i (Finset.mem_univ _)).trans
      unfold rate
      split
      · exact hr
      · exact le_rfl
    obtain ⟨z,hz,hzero⟩ := invisible (err := fun _ => ε) (fun _ => he) hf hsmall
    obtain ⟨hn,hop⟩ := reverse_report hz
    have hneg (i : V) : |div G (-f) i| ≤ ρ := by
      have hi : div G (-f) i = -div G f i := by simpa [total] using hop {i}
      rw [hi,abs_neg]
      exact hcap i
    have h1 := (abs_le.mp (h f z hz hcap)).2
    have h2 := (abs_le.mp (h (-f) (-z) hn hneg)).1
    rw [hp z hzero,hval] at h1
    rw [hp (-z) (fun i hi => by simp [hzero i hi]),hop,hval] at h2
    have hprice : price G A B (rate S ε ρ) ≤ D := by linarith only [h1,h2]
    refine ⟨B, le_trans ?_ hprice⟩
    unfold price
    rw [toll_affine,sum_rate]
    have hc : (diff A B ∩ S).card ≤ min k (diff A B).card :=
      le_min ((Finset.card_le_card Finset.inter_subset_right).trans hs)
        (Finset.card_le_card Finset.inter_subset_left)
    exact add_le_add le_rfl (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sub_nonneg.mpr hr)) _)
  · rintro ⟨B,hD⟩
    obtain ⟨S,hsub,hc⟩ := Finset.exists_subset_card_eq (min_le_right k (diff A B).card)
    let mask (z : V → ℝ) := fun i => if i ∈ S then z i else 0
    refine ⟨fun z => estimate A B (mask z), ?_, ?_⟩
    · apply reads_on (hc.le.trans (min_le_left _ _))
      intro z u hzu
      apply congrArg (estimate A B)
      funext i
      by_cases hi : i ∈ S
      · simp [mask,hi,hzu i hi]
      · simp [mask,hi]
    · intro f z hz hcap
      have hmask : Report G (rate S ε ρ) f (mask z) := by
        refine ⟨hz.1,fun i => ?_⟩
        by_cases hi : i ∈ S
        · simpa [mask,rate,hi] using hz.2 i
        · simpa [mask,rate,hi] using hcap i
      apply (estimate_error A B hmask).trans
      rw [price,sum_rate,Finset.inter_eq_right.mpr hsub,hc,← toll_affine]
      exact hD

end Kasumi
#print axioms Kasumi.toll_mono
#print axioms Kasumi.capped_iff
