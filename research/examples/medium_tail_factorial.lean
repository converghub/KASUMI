import medium_tail_series

/-! Explicit bounds for the entire omitted displacement and gradient.
At a unit label radius the ratio after the first omitted coefficient
is at most one half, uniformly over all remaining directions. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Filter Set
open scoped RealInnerProductSpace Topology

theorem factorial_geometric {m : ℕ} (hm : 0 < m) (i : ℕ) :
    2^i * m.factorial ≤ (i+m).factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add,Nat.factorial_succ,pow_succ',mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

theorem reciprocal_geometric {m : ℕ} (hm : 0 < m) (i : ℕ) :
    1 / ((i+m).factorial : ℝ) ≤ (1/2:ℝ)^i / (m.factorial : ℝ) := by
  rw [div_pow,one_pow,div_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast factorial_geometric hm i

theorem factorial_decay (k : ℕ) :
    Tendsto (fun n : ℕ => 2 / ((n+k).factorial : ℝ)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n : ℕ => (Nat.le_add_right n k).trans
      (Nat.self_le_factorial (n+k))) tendsto_id)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {e : ℕ → H} (he : Orthonormal ℝ e) {x : ℝ} {w : H}
include he

theorem expansion_scaled {k : ℕ} (hk : 0 < k) (N : ℕ) (hx : |x| ≤ 1) :
    ‖expansion e k x - ∑ n ∈ Finset.range N, term e k n x‖ ≤
      |x|^(N+k) * (2 / ((N+k).factorial : ℝ)) := by
  have h := term_summable he k x
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hle (i : ℕ) : ‖term e k (i+N) x‖ ≤
      |x|^(N+k) * ((1/2:ℝ)^i / ((N+k).factorial:ℝ)) := by
    refine (term_le he k (i+N) (x:=x) le_rfl).trans ?_
    rw [Nat.add_assoc, pow_add, mul_div_assoc]
    calc
      _ ≤ |x|^(N+k) / ((i+(N+k)).factorial:ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show |x|^i ≤ 1 from pow_le_one₀ (abs_nonneg x) hx) (show 0 ≤ |x|^(N+k) / ((i+(N+k)).factorial:ℝ)
            by positivity)
      _ = |x|^(N+k) * (1 / ((i+(N+k)).factorial : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_geometric (by omega) i)
        (by positivity)
  have hs : Summable (fun i => ‖term e k (i+N) x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
      ((hg.div_const ((N+k).factorial:ℝ)).mul_left (|x|^(N+k)))
  have hu := hs.tsum_le_tsum hle ((hg.div_const ((N+k).factorial:ℝ)).mul_left (|x|^(N+k)))
  rw [tsum_mul_left,tsum_div_const,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)] at hu
  rw [show ((1-(1/2:ℝ))⁻¹)=2 by norm_num] at hu
  have ha := h.sum_add_tsum_nat_add N
  have hd : expansion e k x - ∑ n ∈ Finset.range N, term e k n x =
      ∑' i, term e k (i+N) x := by
    rw [expansion, ← ha, add_sub_cancel_left]
  rw [hd]
  exact (norm_tsum_le_tsum_norm (f:=fun i => term e k (i+N) x) hs).trans hu

theorem expansion_tail {k : ℕ} (hk : 0 < k) (N : ℕ) (hx : |x| ≤ 1) :
    ‖expansion e k x - ∑ n ∈ Finset.range N, term e k n x‖ ≤
      2 / ((N+k).factorial : ℝ) :=
  (expansion_scaled he hk N hx).trans
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg x) hx))

theorem expansion_unseen {k : ℕ} (hk : 0 < k) (N : ℕ) (hx : |x| ≤ 1)
    (hw : ∀ n < N, ⟪e n,w⟫ = 0) :
    |⟪expansion e k x,w⟫| ≤ 2 / ((N+k).factorial:ℝ) * ‖w‖ := by
  let p := ∑ n ∈ Finset.range N, term e k n x
  have hp : ⟪p,w⟫ = 0 := by
    unfold p
    rw [sum_inner]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [term,real_inner_smul_left,hw n (Finset.mem_range.mp hn),mul_zero]
  have h := (abs_real_inner_le_norm (expansion e k x - p) w).trans
    (mul_le_mul_of_nonneg_right (expansion_tail he hk N hx) (norm_nonneg w))
  rwa [inner_sub_left,hp,sub_zero] at h

theorem series_tail (N : ℕ) (hx : |x| ≤ 1) :
    ‖series e x - ∑ n ∈ Finset.range N, term e 2 n x‖ ≤ 2 / ((N+2).factorial:ℝ) :=
  expansion_tail he (by decide) N hx

theorem seriesGrad_tail (N : ℕ) (hx : |x| ≤ 1) :
    ‖seriesGrad e x - ∑ n ∈ Finset.range N, term e 1 n x‖ ≤ 2 / ((N+1).factorial:ℝ) :=
  expansion_tail he one_pos N hx

theorem series_unseen (N : ℕ) (hx : |x| ≤ 1) (hw : ∀ n < N, ⟪e n,w⟫ = 0) :
    |⟪series e x,w⟫| ≤ 2 / ((N+2).factorial:ℝ) * ‖w‖ :=
  expansion_unseen he (by decide) N hx hw

theorem seriesGrad_unseen (N : ℕ) (hx : |x| ≤ 1) (hw : ∀ n < N, ⟪e n,w⟫ = 0) :
    |⟪seriesGrad e x,w⟫| ≤ 2 / ((N+1).factorial:ℝ) * ‖w‖ :=
  expansion_unseen he one_pos N hx hw

/-- The first omitted coefficient is a lower bound even outside the unit interval. -/
theorem expansion_lower (k N : ℕ) (x : ℝ) :
    |x|^(N+k) / ((N+k).factorial:ℝ) ≤
      ‖expansion e k x - ∑ n ∈ Finset.range N, term e k n x‖ := by
  have hp : ⟪∑ n ∈ Finset.range N, term e k n x,e N⟫ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [term, real_inner_smul_left, he.inner_eq_zero (Finset.mem_range.mp hn).ne, mul_zero]
  have h := abs_real_inner_le_norm
    (expansion e k x - ∑ n ∈ Finset.range N, term e k n x) (e N)
  rwa [inner_sub_left, hp, sub_zero, expansion_coordinate he, abs_div, abs_pow,
    Nat.abs_cast, he.norm_eq_one, mul_one] at h

theorem expansion_tail_pos (k N : ℕ) (hx : x ≠ 0) :
    0 < ‖expansion e k x - ∑ n ∈ Finset.range N, term e k n x‖ :=
  lt_of_lt_of_le (by positivity) (expansion_lower he k N x)

/-- A velocity orthogonal to all evaluations on the unit interval has
zero coefficient in each mode. Isolate the next coefficient at the origin
and let the remaining power of the label tend to zero from the right. -/
theorem series_unique (h : ∀ z ∈ Icc (0:ℝ) 1, ⟪series e z,w⟫ = 0) (n : ℕ) :
    ⟪e n,w⟫ = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let A : ℝ := 2 / ((n+1+2).factorial:ℝ) * ‖w‖
    have hlim : Tendsto (fun z : ℝ => z * A) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using (show Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const A
    have h0 : |⟪e n,w⟫| / ((n+2).factorial:ℝ) ≤ 0 := by
      apply ge_of_tendsto hlim
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with z hz
      have hp := hz.1
      have hu := (abs_real_inner_le_norm
        (expansion e 2 z - ∑ i ∈ Finset.range (n+1), term e 2 i z) w).trans
        (mul_le_mul_of_nonneg_right (expansion_scaled he (by decide : 0 < 2)
          (n+1) ((abs_of_pos hp).trans_le hz.2)) (norm_nonneg w))
      have hc : ⟪∑ i ∈ Finset.range n, term e 2 i z,w⟫ = 0 := by
        rw [sum_inner]
        apply Finset.sum_eq_zero
        intro i hi
        rw [term,real_inner_smul_left,ih i (Finset.mem_range.mp hi),mul_zero]
      rw [inner_sub_left, show expansion e 2 z = series e z from rfl,
        h z ⟨hp.le,hz.2⟩, Finset.sum_range_succ, inner_add_left,hc, zero_add,
        zero_sub,abs_neg, term,real_inner_smul_left,abs_mul,abs_of_pos (by positivity :
          0 < z^(n+2) / ((n+2).factorial:ℝ)), abs_of_pos hp] at hu
      apply le_of_mul_le_mul_left _ (show 0 < z^(n+2) by positivity)
      rw [← mul_div_assoc, ← div_mul_eq_mul_div]
      simpa only [A,show n+1+2 = n+2+1 by omega, pow_succ z (n+2), mul_assoc] using hu
    apply abs_nonpos_iff.mp
    simpa only [zero_mul] using (div_le_iff₀ (by positivity :
      0 < ((n+2).factorial:ℝ))).mp h0

/-- The spatial evaluations cannot be contained in any finite-dimensional
subspace, including subspaces chosen independently of the modal ordering. -/
theorem series_infinite :
    ¬ FiniteDimensional ℝ (Submodule.span ℝ (series e '' Icc (0:ℝ) 1)) := by
  let V := Submodule.span ℝ (series e '' Icc (0:ℝ) 1)
  intro h
  have hV : FiniteDimensional ℝ V := h
  have hp (n : ℕ) : e n ∈ V := by
    have eq : Vᗮᗮ = V := (Submodule.orthogonal_orthogonal_eq_closure V).trans
      V.closed_of_finiteDimensional.submodule_topologicalClosure_eq
    rw [← eq]
    refine (Vᗮ.mem_orthogonal' _).mpr ?_
    intro z hz
    exact series_unique he (fun x hx =>
      (V.mem_orthogonal z).mp hz _ (Submodule.subset_span (mem_image_of_mem _ hx))) n
  have hi : LinearIndependent ℝ (fun n => (⟨e n,hp n⟩ : V)) :=
    LinearIndependent.of_comp V.subtype he.linearIndependent
  exact Infinite.not_finite hi.finite

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.factorial_geometric
#print axioms Kasumi.FreeBoundary.Medium.Tail.reciprocal_geometric
#print axioms Kasumi.FreeBoundary.Medium.Tail.factorial_decay
#print axioms Kasumi.FreeBoundary.Medium.Tail.expansion_scaled
#print axioms Kasumi.FreeBoundary.Medium.Tail.expansion_tail
#print axioms Kasumi.FreeBoundary.Medium.Tail.expansion_unseen
#print axioms Kasumi.FreeBoundary.Medium.Tail.series_tail
#print axioms Kasumi.FreeBoundary.Medium.Tail.seriesGrad_tail
#print axioms Kasumi.FreeBoundary.Medium.Tail.series_unseen
#print axioms Kasumi.FreeBoundary.Medium.Tail.seriesGrad_unseen
#print axioms Kasumi.FreeBoundary.Medium.Tail.expansion_lower
#print axioms Kasumi.FreeBoundary.Medium.Tail.expansion_tail_pos
#print axioms Kasumi.FreeBoundary.Medium.Tail.series_unique
#print axioms Kasumi.FreeBoundary.Medium.Tail.series_infinite
