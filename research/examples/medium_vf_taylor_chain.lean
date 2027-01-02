import medium_vf_tube

/-! Propagate the enclosure along a finite sequence of physical times.
Each step may use its own order, tube and bounds on the coefficients. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified
open Set

/-- The data used to check one normalized time interval. -/
structure TaylorData (ι : Type*) where
  l : ι → ℝ
  u : ι → ℝ
  a : ι → ℝ
  b : ι → ℝ
  order : ℕ
  lower : ι → ℕ → ℝ
  upper : ι → ℕ → ℝ

variable {ι : Type*}

def slab (x : ℝ → ι → ℝ) (s t θ : ℝ) := x (s + θ * (t-s))

/-- The next box can include outward rounding of the endpoint sums. -/
structure TaylorStep (x : ℝ → ι → ℝ) (p q p' q' : ι → ℝ) (d : TaylorData ι) : Prop where
  tube : TubeCheck x p q d.l d.u d.a d.b
  jets : ∀ i, ∃ z, ComponentTaylor d.order x d.l d.u i z (d.lower i) (d.upper i)
  lower : ∀ i, p' i ≤ ∑ j ∈ Finset.range (d.order+1), d.lower i j
  upper : ∀ i, (∑ j ∈ Finset.range (d.order+1), d.upper i j) ≤ q' i

/-- Only the input box of the current step is assumed when checking that step. -/
structure TaylorChain (N : ℕ) (τ : ℕ → ℝ) (x : ℝ → ι → ℝ) (lo hi : ℕ → ι → ℝ)
    (d : ℕ → TaylorData ι) : Prop where
  initial : InBox (x (τ 0)) (lo 0) (hi 0)
  step : ∀ n < N, InBox (x (τ n)) (lo n) (hi n) →
    TaylorStep (slab x (τ n) (τ (n+1))) (lo n) (hi n) (lo (n+1)) (hi (n+1)) (d n)

variable [Finite ι] {x : ℝ → ι → ℝ} {N n : ℕ} {τ : ℕ → ℝ}
  {lo hi : ℕ → ι → ℝ} {d : ℕ → TaylorData ι}

theorem taylor_step {p q p' q' : ι → ℝ} {c : TaylorData ι}
    (h : TaylorStep x p q p' q' c) (h0 : InBox (x 0) p q) : InBox (x 1) p' q' := by
  intro i
  obtain ⟨z,hz⟩ := h.jets i
  exact Icc_subset_Icc (h.lower i) (h.upper i) (tube_taylor_endpoint h.tube h0 hz)

theorem taylor_nodes (h : TaylorChain N τ x lo hi d) (hn : n ≤ N) :
    InBox (x (τ n)) (lo n) (hi n) := by
  induction n with
  | zero => exact h.initial
  | succ n ih =>
    have hi₀ := ih (Nat.le_of_succ_le hn)
    have hs := h.step n hn hi₀
    simpa [slab] using taylor_step hs (by simpa [slab] using hi₀)

theorem taylor_dense (h : TaylorChain N τ x lo hi d) (hn : n < N)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (i : ι) :
    slab x (τ n) (τ (n+1)) θ i ∈
      Icc (∑ j ∈ Finset.range ((d n).order+1), (d n).lower i j * θ^j)
        (∑ j ∈ Finset.range ((d n).order+1), (d n).upper i j * θ^j) := by
  have h0 := taylor_nodes h hn.le
  have hs := h.step n hn h0
  obtain ⟨z,hz⟩ := hs.jets i
  rw [← hz.value θ hθ]
  exact taylor_enclosure (tube_taylor_bounds hs.tube (by simpa [slab] using h0) hz) hθ

theorem taylor_reading_error (h : TaylorChain N τ x lo hi d) (hn : n ≤ N) (i : ι) (r : ℝ) :
    |r - x (τ n) i| ≤ deviation (lo n i) (hi n i) r :=
  limit_error (taylor_nodes h hn i) r

theorem taylor_radius_error (h : TaylorChain N τ x lo hi d) (hn : n ≤ N) (wall : ι) (r : ℝ) :
    |r - Real.sqrt (x (τ n) wall)| ≤
      deviation (Real.sqrt (lo n wall)) (Real.sqrt (hi n wall)) r := by
  have hw := taylor_nodes h hn wall
  exact limit_error ⟨Real.sqrt_le_sqrt hw.1, Real.sqrt_le_sqrt hw.2⟩ r

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.taylor_step
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.taylor_nodes
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.taylor_dense
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.taylor_reading_error
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Verified.taylor_radius_error
