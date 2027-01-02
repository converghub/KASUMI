import medium_ribbon_slope

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled Real Filter Set
open scoped Topology RealInnerProductSpace NNReal

/-- The exact signed derivative of a material profile on the transverse axis. -/
theorem ribbon_line_rate (p : Vec) (q : Ocean) :
    HasDerivAt (fun t => ⟪ribbon t,q⟫) (grad streamL q p 2 0) (p 0) := by
  let w : Vec := Pi.single 0 1
  let f := fun t : ℝ => p + (t - p 0) • w
  have hp : HasDerivAt f w (p 0) := by
    simpa only [one_smul] using
      ((((hasDerivAt_id' (p 0)).sub_const (p 0)).smul_const w).const_add p)
  have he := ((streamL.smooth 2).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt (p 0) hp
  have h := he.inner ℝ (hasDerivAt_const (p 0) q)
  have h0 : f (p 0) = p := by simp [f]
  have heq (t : ℝ) : streamL.e 2 (f t) = ribbon t := by
    change ribbon (f t 0) = _
    simp [f,w, Pi.single_apply]
  simpa only [Function.comp_apply, inner_zero_right, zero_add, h0, heq] using h

theorem ribbon_bump_difference (n : ℕ) (u v : ℝ) :
    |ribbonBump n u - ribbonBump n v| ≤ (16 * 2^(n+1)) * |u-v| := by
  unfold ribbonBump ribbonShape
  apply (ribbon_lipschitz _ _).trans
  let a := 8 * (2^(n+1) * u - 1)
  let b := 8 * (2^(n+1) * v - 1)
  rw [sub_sub_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le b a) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [abs_sub_comm, show a - b = (8*2^(n+1)) * (u-v) by unfold a b; ring, abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 8*2^(n+1))]
  ring

theorem ribbon_amplitude (n : ℕ) :
    (1/2:ℝ)^(n*(n+2)) * (16 * 2^(n+1)) = 32 * (1/2:ℝ)^(n*(n+1)) := by
  rw [show n*(n+2)=n*(n+1)+n by ring, pow_add, pow_succ (2:ℝ)]
  have h : (1/2:ℝ)^n * 2^n = 1 := by rw [← mul_pow]; norm_num
  linear_combination 32 * (1/2:ℝ)^(n*(n+1)) * h

def ribbonTail (N : ℕ) (t : ℝ) := ⟪ribbon t,streamAll⟫ - ⟪ribbon t,streamCut N⟫

theorem ribbon_tail_on {n N : ℕ} {t : ℝ} (h : ribbonBump n t ≠ 0) :
    ribbonTail N t = if n < N then 0 else (1/2:ℝ)^(n*(n+2)) * ribbonBump n t := by
  rw [ribbonTail,ribbon_on h,real_inner_smul_left,real_inner_smul_left,ocean_read,ocean_read,
    stream_all_tail,stream_cut_tail]
  split
  · rw [sub_self]
  · rw [mul_zero,sub_zero,ribbonWeight,show n*(n+2)=n*(n+1)+n by ring,pow_add]
    ring

theorem ribbon_tail_nonneg (N : ℕ) (t : ℝ) : 0 ≤ ribbonTail N t := by
  by_cases h : ∀ n, ribbonBump n t = 0
  · simp [ribbonTail,ribbon_off h]
  push_neg at h
  obtain ⟨n,hn⟩ := h
  rw [ribbon_tail_on hn]
  split
  · exact le_rfl
  · exact mul_nonneg (by positivity) (smoothTransition.nonneg _)

/-- Where the tail vanishes its derivative is zero. Else a neighborhood
is occupied by a single strip, so no sum over the omitted modes occurs. -/
theorem stream_cut_gradient (p : Vec) (N : ℕ) :
    |grad streamL streamAll p 2 0 - grad streamL (streamCut N) p 2 0| ≤
      32 * (1/2 : ℝ)^(N*(N+1)) := by
  have hd : HasDerivAt (ribbonTail N)
      (grad streamL streamAll p 2 0 - grad streamL (streamCut N) p 2 0) (p 0) :=
    (ribbon_line_rate p streamAll).sub (ribbon_line_rate p (streamCut N))
  by_cases hz : ribbonTail N (p 0) = 0
  · have hm : IsLocalMin (ribbonTail N) (p 0) :=
      Eventually.of_forall (fun t => hz.le.trans (ribbon_tail_nonneg N t))
    rw [← hd.deriv,hm.deriv_eq_zero,abs_zero]
    positivity
  obtain ⟨n,hn⟩ : ∃ n, ribbonBump n (p 0) ≠ 0 := by
    by_contra! h
    exact hz (by simp [ribbonTail,ribbon_off h])
  have hle : N ≤ n := by
    by_contra! h
    exact hz (by rw [ribbon_tail_on hn,if_pos h])
  have hu : ∀ᶠ t in 𝓝 (p 0), ribbonBump n t ≠ 0 :=
    (ribbon_bump_smooth n).continuous.continuousAt.eventually_ne hn
  rw [← Real.norm_eq_abs]
  apply hd.le_of_lip' (by positivity)
  filter_upwards [hu] with t ht
  rw [ribbon_tail_on ht, ribbon_tail_on hn, if_neg (not_lt.mpr hle),
    if_neg (not_lt.mpr hle),← mul_sub,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity :
      (0:ℝ) < (1/2:ℝ)^(n*(n+2)))]
  apply (mul_le_mul_of_nonneg_left (ribbon_bump_difference n t (p 0)) (by positivity)).trans
  rw [← mul_assoc,ribbon_amplitude]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul hle
      (Nat.add_le_add_right hle 1))) (by norm_num)) (abs_nonneg _)

theorem ribbon_half_rate : HasDerivAt smoothTransition 2 (1/2) := by
  have hd := (smoothTransition.contDiff (n:=1)).differentiable (by norm_num) (1/2)
  apply hd.hasDerivAt.congr_deriv
  rw [ribbon_transition_deriv,show (1:ℝ)-1/2 = 1/2 by norm_num]
  have hp := expNegInvGlue.pos_of_pos (show (0:ℝ) < 1/2 by norm_num)
  rw [div_eq_iff (by positivity)]
  ring

def ribbonFlank (n : ℕ) := (13/16 : ℝ) * ribbonCenter n

theorem ribbon_flank_rate (n : ℕ) :
    HasDerivAt (ribbonBump n) (16 * 2^(n+1)) (ribbonFlank n) := by
  let f := fun t : ℝ => 8 * (2^(n+1) * t - 1)
  have h0 : f (ribbonFlank n) = -(3/2) := by
    rw [show f (ribbonFlank n) = 8 * (13/16 * (2^(n+1)*ribbonCenter n) - 1)
      by unfold f ribbonFlank; ring, ribbon_center_cancel]
    norm_num
  have hd : HasDerivAt f (8 * 2^(n+1)) (ribbonFlank n) := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' (ribbonFlank n)).const_mul ((2:ℝ)^(n+1))).sub_const 1).const_mul 8)
  have hw : HasDerivAt (fun t => 2 - |f t|) (8 * 2^(n+1)) (ribbonFlank n) := by
    apply ((hd.const_add 2).congr_of_eventuallyEq)
    have hn : f (ribbonFlank n) < 0 := by rw [h0]; norm_num
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hn)] with t ht
    rw [abs_of_neg (show f t < 0 from ht),sub_neg_eq_add]
  have he : HasDerivAt smoothTransition 2 (2 - |f (ribbonFlank n)|) := by
    rw [show (2 - |f (ribbonFlank n)|) = 1/2 by rw [h0,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 3/2)]; norm_num]
    exact ribbon_half_rate
  exact (he.comp (ribbonFlank n) (h:=fun t => 2 - |f t|) hw).congr_deriv (by ring)

/-- The first omitted strip attains the uniform gradient bound at its
left transition midpoint, strictly inside the lake. -/
theorem stream_cut_gradient_attained (N : ℕ) :
    Benchmark.point (ribbonFlank N) 0 ∈ lake.region ∧
      grad streamL streamAll (Benchmark.point (ribbonFlank N) 0) 2 0 -
        grad streamL (streamCut N) (Benchmark.point (ribbonFlank N) 0) 2 0 =
      32 * (1/2 : ℝ)^(N*(N+1)) := by
  let p := Benchmark.point (ribbonFlank N) 0
  have hd : HasDerivAt (ribbonTail N)
      (grad streamL streamAll p 2 0 - grad streamL (streamCut N) p 2 0) (ribbonFlank N) :=
    (ribbon_line_rate p streamAll).sub (ribbon_line_rate p (streamCut N))
  have hn : ribbonBump N (ribbonFlank N) ≠ 0 := by
    intro h
    have hm : IsLocalMin (ribbonBump N) (ribbonFlank N) :=
      Eventually.of_forall fun t => h.le.trans (smoothTransition.nonneg _)
    have he := (ribbon_flank_rate N).deriv.symm.trans hm.deriv_eq_zero
    exact (by positivity : (0:ℝ) < 16 * 2^(N+1)).ne' he
  constructor
  · refine Benchmark.label ?_ (by norm_num)
    rw [ribbonFlank, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 13/16)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans (ribbon_center_inside _)
  · apply hd.unique
    rw [← ribbon_amplitude]
    refine ((ribbon_flank_rate N).const_mul ((1/2:ℝ)^(N*(N+2)))).congr_of_eventuallyEq ?_
    filter_upwards [(ribbon_flank_rate N).continuousAt.eventually_ne hn] with t ht
    rw [ribbon_tail_on ht,if_neg (lt_irrefl _)]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.ribbon_line_rate
#print axioms Kasumi.FreeBoundary.Medium.ribbon_bump_difference
#print axioms Kasumi.FreeBoundary.Medium.ribbon_amplitude
#print axioms Kasumi.FreeBoundary.Medium.ribbon_tail_on
#print axioms Kasumi.FreeBoundary.Medium.ribbon_tail_nonneg
#print axioms Kasumi.FreeBoundary.Medium.stream_cut_gradient
#print axioms Kasumi.FreeBoundary.Medium.ribbon_half_rate
#print axioms Kasumi.FreeBoundary.Medium.ribbon_flank_rate
#print axioms Kasumi.FreeBoundary.Medium.stream_cut_gradient_attained
