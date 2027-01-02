import medium_vf_taylor

/-! A precomputed box for the entire time step. Bounds on the right hand
side are needed only inside this box, strictly between the two endpoints. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified
open Set

variable {ι : Type*}

def InBox (x l u : ι → ℝ) : Prop := ∀ i, x i ∈ Icc (l i) (u i)

/-- The rates include the time step because time here runs from zero to one. -/
structure TubeCheck (x : ℝ → ι → ℝ) (p q l u a b : ι → ℝ) : Prop where
  cont : ∀ i, ContinuousOn (fun t => x t i) (Icc 0 1)
  rate : ∀ t ∈ Ioo (0:ℝ) 1, InBox (x t) l u → ∀ i,
    ∃ v ∈ Icc (a i) (b i), HasDerivAt (fun s => x s i) v t
  lower : ∀ i, l i < p i + min 0 (a i)
  upper : ∀ i, q i + max 0 (b i) < u i

variable {x : ℝ → ι → ℝ} {p q l u a b : ι → ℝ}

/-- The mean value theorem only uses points strictly before t. -/
theorem tube_growth (h : TubeCheck x p q l u a b) (h0 : InBox (x 0) p q)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hprev : ∀ s ∈ Ioo (0:ℝ) t, InBox (x s) l u) (i : ι) :
    x t i ∈ Icc (p i + min 0 (a i)) (q i + max 0 (b i)) := by
  have step : ∃ v ∈ Icc (min 0 (a i)) (max 0 (b i)), x t i = x 0 i + v*t := by
    rcases ht.1.eq_or_lt with he | hp
    · exact ⟨0, ⟨min_le_left _ _, le_max_left _ _⟩, by rw [← he, zero_mul, add_zero]⟩
    have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :=
      h.rate s ⟨hs.1, hs.2.trans_le ht.2⟩ (hprev s hs) i
    obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope (fun r => x r i) hp
      ((h.cont i).mono (Icc_subset_Icc_right ht.2))
      (fun r hr => (hd r hr).choose_spec.2.differentiableAt.differentiableWithinAt)
    obtain ⟨v, hv, hdv⟩ := hd s hs
    rw [hdv.deriv, sub_zero, eq_div_iff hp.ne'] at he
    exact ⟨v, ⟨(min_le_right _ _).trans hv.1, hv.2.trans (le_max_right _ _)⟩, by linarith⟩
  obtain ⟨v, hv, he⟩ := step
  rw [he]
  have hl := mul_le_mul_of_nonpos_left ht.2 (min_le_left 0 (a i))
  have hu := mul_le_mul_of_nonneg_left ht.2 (le_max_left 0 (b i))
  rw [mul_one] at hl hu
  exact ⟨add_le_add (h0 i).1 (hl.trans (mul_le_mul_of_nonneg_right hv.1 ht.1)),
    add_le_add (h0 i).2 ((mul_le_mul_of_nonneg_right hv.2 ht.1).trans hu)⟩

variable [Finite ι]

/-- No coordinate can reach either face of the proposed box. At a first
contact the mean value bound still puts that coordinate in the interior. -/
theorem tube_strict (h : TubeCheck x p q l u a b) (h0 : InBox (x 0) p q)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : ι) : x t i ∈ Ioo (l i) (u i) := by
  let bad := ⋃ j, {s ∈ Icc (0:ℝ) 1 | x s j ≤ l j} ∪ {s ∈ Icc (0:ℝ) 1 | u j ≤ x s j}
  have hc : IsCompact bad := isCompact_iUnion fun j =>
    (isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le (h.cont j) continuousOn_const)
      (fun _ hs => hs.1)).union
    (isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const (h.cont j))
      (fun _ hs => hs.1))
  have mem {s : ℝ} (hs : s ∈ Icc 0 1) (j : ι) (hn : x s j ∉ Ioo (l j) (u j)) :
      s ∈ bad := by
    refine mem_iUnion.mpr ⟨j, ?_⟩
    by_cases hl : l j < x s j
    · exact Or.inr ⟨hs, le_of_not_gt (fun hu => hn ⟨hl,hu⟩)⟩
    exact Or.inl ⟨hs, le_of_not_gt hl⟩
  by_contra hn
  obtain ⟨r, hr, hmin⟩ := hc.exists_isLeast ⟨t, mem ht i hn⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hr
  have hr' : r ∈ Icc (0:ℝ) 1 := hj.elim (fun hl => hl.1) (fun hu => hu.1)
  have prev (s : ℝ) (hs : s ∈ Ioo 0 r) : InBox (x s) l u := by
    intro k
    apply Ioo_subset_Icc_self
    exact by_contra fun hk => hs.2.not_le (hmin (mem ⟨hs.1.le,hs.2.le.trans hr'.2⟩ k hk))
  have hg := tube_growth h h0 hr' prev j
  exact hj.elim (fun hl => (h.lower j).not_le (hg.1.trans hl.2))
    (fun hu => (h.upper j).not_le (hu.2.trans hg.2))

theorem tube_enclosure (h : TubeCheck x p q l u a b) (h0 : InBox (x 0) p q) :
    ∀ t ∈ Icc (0:ℝ) 1, InBox (x t) l u :=
  fun t ht i => Ioo_subset_Icc_self (tube_strict h h0 t ht i)

/-- The remainder estimate may depend on all coordinates of the state. -/
structure ComponentTaylor (r : ℕ) (x : ℝ → ι → ℝ) (l u : ι → ℝ) (i : ι)
    (z : ℕ → ℝ → ℝ) (L U : ℕ → ℝ) : Prop extends NormalizedJet r z where
  value : ∀ t ∈ Icc (0:ℝ) 1, z 0 t = x t i
  initial : ∀ k < r, z k 0 ∈ Icc (L k) (U k)
  remainder : ∀ t ∈ Icc (0:ℝ) 1, InBox (x t) l u → z r t ∈ Icc (L r) (U r)

variable {r : ℕ} {i : ι} {z : ℕ → ℝ → ℝ} {L U : ℕ → ℝ}

theorem tube_taylor_bounds (h : TubeCheck x p q l u a b) (h0 : InBox (x 0) p q)
    (hz : ComponentTaylor r x l u i z L U) : TaylorBounds r z L U :=
  ⟨hz.toNormalizedJet, hz.initial, fun t ht => hz.remainder t ht (tube_enclosure h h0 t ht)⟩

theorem tube_taylor_endpoint (h : TubeCheck x p q l u a b) (h0 : InBox (x 0) p q)
    (hz : ComponentTaylor r x l u i z L U) :
    x 1 i ∈ Icc (∑ j ∈ Finset.range (r+1), L j) (∑ j ∈ Finset.range (r+1), U j) := by
  rw [← hz.value 1 (right_mem_Icc.mpr zero_le_one)]
  exact taylor_endpoint (tube_taylor_bounds h h0 hz)

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.tube_growth
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.tube_strict
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.tube_enclosure
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.tube_taylor_bounds
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.tube_taylor_endpoint
