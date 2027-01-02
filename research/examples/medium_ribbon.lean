import medium_duo_mass
import medium_ribbon_curve

/-! A concrete infinite Hilbert space of visible material motions on the lake.
The first two coordinates retain the translation and shear of the solid.
Every higher coordinate independently moves a strip of fluid along axis 2. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled
open scoped RealInnerProductSpace

def streamPick : Ocean →L[ℝ] Duo :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 => innerSL ℝ (oceanMode i.val))

theorem stream_pick_apply (v : Ocean) (i : Fin 2) : streamPick v i = v i.val :=
  ocean_read i.val v

def streamEmbed (a : Duo) : Ocean := a 0 • oceanMode 0 + a 1 • oceanMode 1

theorem stream_embed_tail (a : Duo) (n : ℕ) : streamEmbed a (n+2) = 0 := by
  simp [streamEmbed, oceanMode, lp.single_apply, Pi.single_apply]

theorem stream_pick_embed (a : Duo) : streamPick (streamEmbed a) = a := by
  ext i
  rw [stream_pick_apply]
  fin_cases i <;> simp [streamEmbed, oceanMode, lp.single_apply, Pi.single_apply]

def streamL : Kernel Ocean where
  e i x :=
    if i = 1 then oceanMode 0 + profile (x 0) • oceanMode 1
    else if i = 2 then ribbon (x 0) else 0
  smooth i := by
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const.add
        ((profile_smooth.comp (contDiff_apply ℝ ℝ (0 : Axis))).smul contDiff_const)
    · have h : ContDiff ℝ 2 ribbon := ribbon_smooth.of_le (by decide)
      exact h.comp (contDiff_apply ℝ ℝ (0 : Axis))

theorem stream_triangular : Triangular streamL := by
  intro i x y he
  fin_cases i
  · rfl
  · simp [streamL, he 0 (by decide)]
  · simp [streamL, he 0 (by decide)]

theorem stream_vertical (q : Ocean) (x : Vec) :
    displ streamL q x 1 = displ duoKernel (streamPick q) x 1 := by
  rw [duo_value]
  simp [displ, streamL, stream_pick_apply, inner_add_left, real_inner_smul_left, ocean_read]

theorem stream_transverse (q : Ocean) (x : Vec) :
    displ streamL q x 2 = ⟪ribbon (x 0),q⟫ := rfl

theorem stream_unit (a : Duo) (x : Vec) :
    displ streamL (streamEmbed a) x = displ duoKernel a x := by
  funext i
  fin_cases i
  · simp [displ, streamL, duoKernel]
  · exact (stream_vertical (streamEmbed a) x).trans
      (congrArg (fun v => displ duoKernel v x 1) (stream_pick_embed a))
  · erw [stream_transverse, ribbon_orthogonal _ _ (stream_embed_tail a)]
    simp [duo_value]

theorem stream_solid (q : Ocean) (x : Vec) (hx : x 0 < 0) :
    displ streamL q x = displ duoKernel (streamPick q) x := by
  funext i
  fin_cases i
  · simp [displ, streamL, duoKernel]
  · exact stream_vertical q x
  · erw [stream_transverse, ribbon_nonpos hx.le, inner_zero_left]
    simp [duo_value]

theorem stream_probe (q : Ocean) (n : ℕ) :
    displ streamL q (Benchmark.point (ribbonCenter n) 0) 2 =
      ribbonWeight n * q (n+2) := by
  rw [stream_transverse]
  change ⟪ribbon (ribbonCenter n),q⟫ = _
  rw [ribbon_probe, real_inner_smul_left, ocean_read]

theorem stream_visible : Visible streamL lake := by
  intro q hq
  have hd : streamPick q = 0 := by
    apply duo_visible
    intro x hx
    funext i
    fin_cases i
    · simp [duo_value]
    · exact (stream_vertical q x).symm.trans (congrFun (hq x hx) 1)
    · simp [duo_value]
  apply lp.ext
  funext n
  match n with
  | 0 => exact (stream_pick_apply q 0).symm.trans (congrArg (fun a : Duo => a 0) hd)
  | 1 => exact (stream_pick_apply q 1).symm.trans (congrArg (fun a : Duo => a 1) hd)
  | n+2 =>
    have he := stream_probe q n
    rw [hq _ (Benchmark.label (ribbon_center_inside n) (by norm_num)), Pi.zero_apply] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (ribbon_weight_pos n).ne'

theorem stream_deriv (q : Ocean) (t : ℝ) :
    HasDerivAt (fun z => displ streamL q (Benchmark.point z 0) 2)
      (grad streamL q (Benchmark.point t 0) 2 0) t := by
  have hp : HasDerivAt (fun z => Benchmark.point z 0) (Pi.single 0 1) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [Benchmark.point, Pi.single_apply, hasDerivAt_id', hasDerivAt_const]
  have he := ((streamL.smooth 2).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hp
  simpa only [Function.comp_apply, inner_zero_right, zero_add] using
    he.inner ℝ (hasDerivAt_const t q)

theorem stream_left_edge (q : Ocean) (n : ℕ) :
    displ streamL q (Benchmark.point (3 * ribbonCenter n / 4) 0) 2 = 0 := by
  rw [stream_transverse]
  change ⟪ribbon (3 * ribbonCenter n / 4),q⟫ = 0
  suffices ribbon (3 * ribbonCenter n / 4) = 0 by rw [this, inner_zero_left]
  apply ribbon_off
  intro m
  by_contra h
  rcases le_or_gt m n with hm | hm
  · linarith only [(ribbon_inside h).1, ribbon_center_anti.antitone hm]
  · have he := ribbon_center_anti.antitone (show n + 1 ≤ m from hm)
    rw [ribbon_center_succ] at he
    linarith only [(ribbon_inside h).2, he, ribbon_center_pos n]

/-- A nonzero coefficient forces a nonzero spatial derivative inside its own
strip, even when all the other coordinates are active simultaneously. -/
theorem stream_gradient_probe (q : Ocean) (n : ℕ) :
    ∃ t ∈ Set.Ioo (3 * ribbonCenter n / 4) (ribbonCenter n),
      grad streamL q (Benchmark.point t 0) 2 0 =
        ribbonWeight n * q (n+2) / (ribbonCenter n / 4) := by
  have hlt : 3 * ribbonCenter n / 4 < ribbonCenter n := by
    linarith only [ribbon_center_pos n]
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope
    (fun z => displ streamL q (Benchmark.point z 0) 2)
    (fun z => grad streamL q (Benchmark.point z 0) 2 0) hlt
    (fun z _ => (stream_deriv q z).continuousAt.continuousWithinAt)
    (fun z _ => stream_deriv q z)
  rw [stream_probe, stream_left_edge, sub_zero,
    show ribbonCenter n - 3 * ribbonCenter n / 4 = ribbonCenter n / 4 by ring] at he
  exact ⟨t,ht,he⟩

theorem stream_gradient_active (q : Ocean) (n : ℕ) (hq : q (n+2) ≠ 0) :
    ∃ x ∈ lake.region, 0 < x 0 ∧ grad streamL q x 2 0 ≠ 0 := by
  obtain ⟨t, ht, he⟩ := stream_gradient_probe q n
  have ht0 : 0 < t := by linarith only [ht.1, ribbon_center_pos n]
  have ht1 : |t| ≤ 1 := by
    rw [abs_of_pos ht0]
    exact ht.2.le.trans ((le_abs_self _).trans (ribbon_center_inside n))
  refine ⟨Benchmark.point t 0, Benchmark.label ht1 (by norm_num), ht0, ?_⟩
  rw [he]
  exact div_ne_zero (mul_ne_zero (ribbon_weight_pos n).ne' hq)
    (div_pos (ribbon_center_pos n) (by norm_num)).ne'

/-- One velocity with all countably many transverse coordinates present. -/
def streamAll : Ocean := ∑' n : ℕ, (1/2 : ℝ)^n • oceanMode (n+2)

def streamCut (N : ℕ) : Ocean :=
  ∑ n ∈ Finset.range N, (1/2 : ℝ)^n • oceanMode (n+2)

theorem stream_summable : Summable (fun n : ℕ => (1/2 : ℝ)^n • oceanMode (n+2)) := by
  refine Summable.of_norm_bounded _ (summable_geometric_of_lt_one
    (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)) ?_
  intro n
  rw [norm_smul, ocean_orthonormal.norm_eq_one, mul_one, Real.norm_of_nonneg (by positivity)]

theorem stream_pick_mode (n : ℕ) : streamPick (oceanMode (n+2)) = 0 := by
  ext i
  rw [stream_pick_apply]
  fin_cases i <;> simp [oceanMode, lp.single_apply, Pi.single_apply]

theorem stream_all_pick : streamPick streamAll = 0 := by
  rw [streamAll, streamPick.map_tsum stream_summable]
  simp [stream_pick_mode]

theorem stream_cut_pick (N : ℕ) : streamPick (streamCut N) = 0 := by
  simp [streamCut, map_sum, stream_pick_mode]

theorem stream_all_tail (n : ℕ) : streamAll (n+2) = (1/2 : ℝ)^n := by
  rw [← ocean_read]
  change innerSL ℝ (oceanMode (n+2)) streamAll = _
  rw [streamAll, (innerSL ℝ (oceanMode (n+2))).map_tsum stream_summable]
  change ∑' m : ℕ, ⟪oceanMode (n+2),(1/2 : ℝ)^m • oceanMode (m+2)⟫ = _
  rw [tsum_eq_single n]
  · simp [real_inner_smul_right, orthonormal_iff_ite.mp ocean_orthonormal]
  · intro m hm
    simp [real_inner_smul_right, orthonormal_iff_ite.mp ocean_orthonormal, Ne.symm hm]

theorem stream_cut_tail (N n : ℕ) :
    streamCut N (n+2) = if n < N then (1/2 : ℝ)^n else 0 := by
  rw [← ocean_read, streamCut, inner_sum]
  simp [real_inner_smul_right, orthonormal_iff_ite.mp ocean_orthonormal]

theorem stream_all_gradient (n : ℕ) :
    ∃ t ∈ Set.Ioo (3 * ribbonCenter n / 4) (ribbonCenter n),
      0 < grad streamL streamAll (Benchmark.point t 0) 2 0 := by
  obtain ⟨t, ht, he⟩ := stream_gradient_probe streamAll n
  refine ⟨t, ht, ?_⟩
  rw [he, stream_all_tail]
  exact div_pos (mul_pos (ribbon_weight_pos n) (by positivity))
    (div_pos (ribbon_center_pos n) (by norm_num))

theorem ribbon_mode_read (n : ℕ) (t : ℝ) :
    ⟪ribbon t,oceanMode (n+2)⟫ = ribbonWeight n * ribbonBump n t := by
  by_cases h : ∀ m, ribbonBump m t = 0
  · rw [ribbon_off h, inner_zero_left, h, mul_zero]
  push_neg at h
  obtain ⟨m,hm⟩ := h
  rw [ribbon_on hm, real_inner_smul_left, orthonormal_iff_ite.mp ocean_orthonormal]
  by_cases he : n = m
  · subst n
    simp
  · simp [ribbon_unique hm he, Ne.symm he]

/-- The scalar sum used to compute the transverse velocity at a material label. -/
theorem stream_cut_formula (t : ℝ) (N : ℕ) :
    ⟪ribbon t,streamCut N⟫ =
      ∑ n ∈ Finset.range N, (1/2 : ℝ)^(n*(n+2)) * ribbonBump n t := by
  rw [streamCut, inner_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [real_inner_smul_right, ribbon_mode_read, ribbonWeight, ← mul_assoc, ← pow_add,
    show n + n*(n+1) = n*(n+2) by ring]

theorem ribbon_term_sharp (n : ℕ) (t : ℝ) :
    |ribbonWeight n * ribbonBump n t| ≤ (1/2 : ℝ)^(n*(n+1)) := by
  have h : ribbonBump n t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rw [abs_of_nonneg (mul_nonneg (ribbon_weight_pos n).le h.1)]
  exact mul_le_of_le_one_right (ribbon_weight_pos n).le h.2

theorem ribbon_term_bound (n : ℕ) (t : ℝ) :
    |ribbonWeight n * ribbonBump n t| ≤ (1/2 : ℝ)^n :=
  (ribbon_term_sharp n t).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))

/-- Disjoint supports remove the summation factor in the truncation error. -/
theorem stream_cut_sharp (t : ℝ) (N : ℕ) :
    |⟪ribbon t,streamAll⟫ - ⟪ribbon t,streamCut N⟫| ≤ (1/2 : ℝ)^(N*(N+2)) := by
  by_cases h : ∀ n, ribbonBump n t = 0
  · rw [ribbon_off h, inner_zero_left, inner_zero_left, sub_zero, abs_zero]
    positivity
  push_neg at h
  obtain ⟨n, hn⟩ := h
  rw [ribbon_on hn, real_inner_smul_left, real_inner_smul_left, ocean_read, ocean_read,
    stream_all_tail, stream_cut_tail]
  split
  · rw [sub_self, abs_zero]
    positivity
  next hle =>
    rw [mul_zero, sub_zero, abs_mul, abs_of_pos (show (0:ℝ) < (1/2 : ℝ)^n by positivity)]
    calc
      _ ≤ (1/2 : ℝ)^(n*(n+1)) * (1/2 : ℝ)^n :=
        mul_le_mul_of_nonneg_right (ribbon_term_sharp n t) (by positivity)
      _ = (1/2 : ℝ)^(n*(n+2)) := by rw [← pow_add]; ring_nf
      _ ≤ (1/2 : ℝ)^(N*(N+2)) := pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.mul_le_mul (le_of_not_gt hle) (Nat.add_le_add_right (le_of_not_gt hle) 2))

theorem stream_cut_bound (t : ℝ) (N : ℕ) :
    |⟪ribbon t,streamAll⟫ - ⟪ribbon t,streamCut N⟫| ≤ (1/4 : ℝ)^N := by
  refine (stream_cut_sharp t N).trans ?_
  rw [show (1/4:ℝ) = (1/2)^2 by norm_num, ← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)

theorem stream_cut_attained (N : ℕ) :
    |⟪ribbon (ribbonCenter N),streamAll⟫ -
      ⟪ribbon (ribbonCenter N),streamCut N⟫| = (1/2 : ℝ)^(N*(N+2)) := by
  rw [ribbon_probe, real_inner_smul_left, real_inner_smul_left, ocean_read, ocean_read,
    stream_all_tail, stream_cut_tail, if_neg (lt_irrefl N), mul_zero, sub_zero, ribbonWeight,
    ← pow_add, show N*(N+1)+N = N*(N+2) by ring, abs_of_pos (by positivity)]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.stream_pick_apply
#print axioms Kasumi.FreeBoundary.Medium.stream_embed_tail
#print axioms Kasumi.FreeBoundary.Medium.stream_pick_embed
#print axioms Kasumi.FreeBoundary.Medium.stream_triangular
#print axioms Kasumi.FreeBoundary.Medium.stream_vertical
#print axioms Kasumi.FreeBoundary.Medium.stream_transverse
#print axioms Kasumi.FreeBoundary.Medium.stream_unit
#print axioms Kasumi.FreeBoundary.Medium.stream_solid
#print axioms Kasumi.FreeBoundary.Medium.stream_probe
#print axioms Kasumi.FreeBoundary.Medium.stream_visible
#print axioms Kasumi.FreeBoundary.Medium.stream_deriv
#print axioms Kasumi.FreeBoundary.Medium.stream_left_edge
#print axioms Kasumi.FreeBoundary.Medium.stream_gradient_probe
#print axioms Kasumi.FreeBoundary.Medium.stream_gradient_active
#print axioms Kasumi.FreeBoundary.Medium.stream_summable
#print axioms Kasumi.FreeBoundary.Medium.stream_pick_mode
#print axioms Kasumi.FreeBoundary.Medium.stream_all_pick
#print axioms Kasumi.FreeBoundary.Medium.stream_cut_pick
#print axioms Kasumi.FreeBoundary.Medium.stream_all_tail
#print axioms Kasumi.FreeBoundary.Medium.stream_cut_tail
#print axioms Kasumi.FreeBoundary.Medium.stream_all_gradient
#print axioms Kasumi.FreeBoundary.Medium.ribbon_mode_read
#print axioms Kasumi.FreeBoundary.Medium.stream_cut_formula
#print axioms Kasumi.FreeBoundary.Medium.ribbon_term_sharp
#print axioms Kasumi.FreeBoundary.Medium.ribbon_term_bound
#print axioms Kasumi.FreeBoundary.Medium.stream_cut_sharp
#print axioms Kasumi.FreeBoundary.Medium.stream_cut_bound
#print axioms Kasumi.FreeBoundary.Medium.stream_cut_attained
