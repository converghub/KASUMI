import ImpactBlockingCircuit

/-! All paths in the width program are constant. With data in any real subfield,
the optimum, both optimizing prices, and a sharp three-row multiplier vector
may be taken in that field, even if the original system has no strict point. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {K : Subfield ℝ} {w : Weights (Cut ι)}

structure Input (K : Subfield ℝ) (t τ σ p q : ℝ) (A : ι → Reading) : Prop where
  time : t ∈ K
  volume : τ ∈ K
  entropy : σ ∈ K
  pressure : p ∈ K
  temperature : q ∈ K
  readings : ∀ i, readOver K (A i)

theorem rows_in (h : Input K t τ σ p q A) (i : Side ι) :
    rowOver K (sensor t τ σ p q A i) := by
  rcases i with i|(_|_)
  · exact rows_over h.time h.volume h.entropy h.readings (.inl i)
  · exact ⟨K.neg_mem h.pressure,K.zero_mem,K.one_mem,K.zero_mem,K.zero_mem⟩
  exact ⟨K.neg_mem h.temperature,K.zero_mem,K.zero_mem,K.one_mem,K.zero_mem⟩

theorem width_in (h : Input K t τ σ p q A) (z : Cut ι) : rowOver K (width t τ σ p q A z) := by
  rcases z with ⟨i,j⟩|b
  · obtain ⟨ha,_,hb,hc,hd⟩ := rows_in h (.inl (i,false))
    obtain ⟨he,_,hf,hg,hh⟩ := rows_in h (.inl (j,true))
    exact ⟨K.add_mem ha he,K.neg_mem K.one_mem,K.add_mem hb hf,K.add_mem hc hg,K.add_mem hd hh⟩
  exact rows_in h (.inr b)

theorem width_constant (i j k : Cut ι) :
    constantPath (width t τ σ p q A i) (width t τ σ p q A j) (width t τ σ p q A k) :=
  ⟨same_side (curvature_eq _) (curvature_eq _) (iff_of_false (upper_only _) (upper_only _)),
    same_side (curvature_eq _) (curvature_eq _) (iff_of_false (upper_only _) (upper_only _))⟩

theorem support_over {κ : Type*} {f : κ → Cut ι} {b : Weights κ}
    (hk : Input K t τ σ p q A) (ht : 0 < t)
    (h : Stationary (width t τ σ p q A ∘ f) u r b)
    (hm : mass (width t τ σ p q A ∘ f) b ≠ 0) : u ∈ K ∧ quoteOver K r := by
  let Z := width t τ σ p q A ∘ f
  have ht' : 0 < 2*t := by positivity
  have hz : Curvature (2*t) Z := fun j => curvature t τ σ p q A (f j)
  obtain ⟨w,hw,hd⟩ := ordered h hm
  have he : mass Z w ≠ 0 := by
    have h0 (j : κ) : (Z j).d ≤ 0 := not_lt.mp (upper_only (f j))
    have h1 := mul_neg_of_pos_of_neg hw.ha (lt_of_le_of_ne (h0 w.i) hd)
    exact (add_neg_of_neg_of_nonpos (add_neg_of_neg_of_nonpos h1
      (mul_nonpos_of_nonneg_of_nonpos hw.hb.le (h0 w.j)))
      (mul_nonpos_of_nonneg_of_nonpos hw.hc.le (h0 w.k))).ne
  have h1 := (mul_pos ht' (abs_pos.mpr he)).trans_le (mass_bound ht'.le hz hw)
  have h2 := (mul_pos ht' (abs_pos.mpr hd)).trans_le (hz w.i)
  have hp := path_at hw h1.ne' h2.ne'
  have hfield := node_over (width_in hk (f w.i)) (width_in hk (f w.j)) (width_in hk (f w.k))
  have hpath : constantPath (Z w.i) (Z w.j) (Z w.k) := width_constant _ _ _
  have hn := node_eq hd hpath hw.ei hp
  simp only [Z,Function.comp_apply] at hn
  rw [hn] at hfield
  exact hfield

variable [Finite ι] [Nonempty ι]

theorem peak_over (hk : Input K t τ σ p q A) (ht : 0 < t) :
    ∃ u r w, Stationary (width t τ σ p q A) u r w ∧
      u ∈ K ∧ quoteOver K r ∧ weightOver K w := by
  obtain ⟨u,r,w,h⟩ := peak ht τ σ p q A
  obtain ⟨_,_,hs⟩ := baseline t τ σ p q A
  have hm := mass_neg h ht hs
  obtain ⟨hu,hr⟩ := support_over hk ht (f := id) h hm.ne
  obtain ⟨b,hb,hk'⟩ := extract_over (width_in hk) hr
    ((exact_test (by positivity : 0 ≤ 2*t) (curvature t τ σ p q A)).mpr ⟨w,h⟩)
  exact ⟨u,r,b,hb,hu,hr,hk'⟩

theorem obstruction_over (hk : Input K t τ σ p q A) (ht : 0 < t) :
    (¬ ∃ v, Strict (sensor t τ σ p q A) v) ↔
    ∃ w, Refutes (width t τ σ p q A) w ∧ 0 < total (width t τ σ p q A) w ∧
      weightOver K w := by
  constructor
  · intro hn
    obtain ⟨u,r,w,h,_,_,hw⟩ := peak_over hk ht
    obtain ⟨_,_,hs⟩ := baseline t τ σ p q A
    refine ⟨w,negative_peak ht h (not_lt.mp (mt (decision ht h).mpr hn)),?_,hw⟩
    rw [total_eq]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) (mass_neg h ht hs)
  rintro ⟨w,hw,_,_⟩
  exact (alternative ht).mpr ⟨w,hw⟩

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.rows_in
#print axioms Kasumi.Impact.Envelope.Blocking.width_in
#print axioms Kasumi.Impact.Envelope.Blocking.width_constant
#print axioms Kasumi.Impact.Envelope.Blocking.support_over
#print axioms Kasumi.Impact.Envelope.Blocking.peak_over
#print axioms Kasumi.Impact.Envelope.Blocking.obstruction_over
