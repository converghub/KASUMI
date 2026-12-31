import quad_cube
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Exact moment and minimax error of real-valued midpoint cubature
on sup cubes, including adaptive deterministic rules with bounded noise.
The count and the radius for rational inputs are computable. -/
noncomputable section

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


/-- Mean sup distance from the centre of a cube of radius r. -/
def meanDist (n : ℕ) (r : ℝ) := (n:ℝ) / (n+1) * r

theorem ball_real (c : Space n) (hr : 0 ≤ R) :
    volume.real (closedBall c R) = (2*R)^n := by
  rw [Measure.real,Real.volume_pi_closedBall _ hr,Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]

theorem openBall_real (c : Space n) (hr : 0 < R) :
    volume.real (ball c R) = (2*R)^n := by
  rw [Measure.real,Real.volume_pi_ball _ hr,Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]

/-- The exact tail integral used both for a single cell and for the
lower bound on arbitrary cubature rules. -/
theorem tail_integral (n : ℕ) (hr : 0 ≤ R) (m : ℝ) :
    (∫ s in Ioc 0 R, m * (2*R)^n - m * (2*s)^n) = m * (2*R)^n * meanDist n R := by
  have hc : Continuous (fun s : ℝ => m * (2*s)^n) :=
    continuous_const.mul ((continuous_const.mul continuous_id').pow _)
  rw [← intervalIntegral.integral_of_le hr,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_const_mul]
  simp only [mul_pow,intervalIntegral.integral_const_mul,integral_pow,
    zero_pow (Nat.succ_ne_zero n),sub_zero,pow_succ,meanDist]
  field_simp
  ring

theorem dist_tail (c : Space n) (hr : 0 ≤ R) {s : ℝ} (hs : s ∈ Ioc 0 R) :
    (volume.restrict (closedBall c R)).real {x | s ≤ dist x c} =
      (2*R)^n - (2*s)^n := by
  have hs' : ball c s ⊆ closedBall c R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hs.2)
  have h : {x | s ≤ dist x c} ∩ closedBall c R = closedBall c R \ ball c s := by
    ext x
    simp only [mem_inter_iff,mem_setOf_eq,mem_diff,mem_ball,not_lt,and_comm]
  have hm : MeasurableSet {x | s ≤ dist x c} :=
    measurableSet_le measurable_const (measurable_id.dist measurable_const)
  rw [measureReal_restrict_apply hm,h,measureReal_diff hs' measurableSet_ball
      (measure_closedBall_lt_top.ne),ball_real c hr,openBall_real c hs.1]

theorem moment (c : Space n) (hr : 0 ≤ R) :
    (∫ x in closedBall c R, dist x c) = (2*R)^n * meanDist n R := by
  have hf : IntegrableOn (fun x => dist x c) (closedBall c R) :=
    (continuous_id'.dist continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  rw [Integrable.integral_eq_integral_Ioc_meas_le (M:=R) hf
    (Filter.Eventually.of_forall fun _ => dist_nonneg)
    (by filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx; exact hx)]
  have h := tail_integral n hr 1
  simp only [one_mul] at h
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ hs => dist_tail c hr hs

theorem cell_moment (hr : 0 < R) (hn : 0 < N) (j : Tile n N) :
    (∫ x in cell R j, dist x (center R j)) = weight n N R * meanDist n (R/N) := by
  rw [setIntegral_congr_set (cell_ball hr hn j),moment _ (by positivity),weight,step,mul_div_assoc]

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


variable {f u : Space n → ℝ} {y : Tile n N → ℝ}

/-- The local envelope has an explicit integral, without replacing the
distance by its maximum. -/
theorem affine_int (hr : 0 < R) (hn : 0 < N) (j : Tile n N) (L e : ℝ) :
    IntegrableOn (fun x => L * dist x (center R j) + e) (cell R j) := by
  have hc : Continuous (fun x => L * dist x (center R j) + e) :=
    (continuous_const.mul (continuous_id'.dist continuous_const)).add continuous_const
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    (show cell R j ⊆ closedBall (center R j) (R/N) from
      fun _ hx => mem_closedBall.mpr (center_dist hr hn hx))

theorem affine_value (hr : 0 < R) (hn : 0 < N) (j : Tile n N) (L e : ℝ) :
    (∫ x in cell R j, L * dist x (center R j) + e) =
      weight n N R * (L * meanDist n (R/N) + e) := by
  have hc : Continuous (fun x => L * dist x (center R j)) :=
    continuous_const.mul (continuous_id'.dist continuous_const)
  have h : IntegrableOn (fun x => L * dist x (center R j)) (cell R j) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    (show cell R j ⊆ closedBall (center R j) (R/N) from
      fun _ hx => mem_closedBall.mpr (center_dist hr hn hx))
  rw [integral_add h (integrableOn_const.mpr (.inr (cell_finite hr hn j))),
    integral_const_mul,cell_moment hr hn,setIntegral_const,cell_real hr hn,smul_eq_mul]
  ring

/-- The integrand approximating f can itself vary across each cell.
The common integrable residual is charged only once over the entire cube. -/
theorem integrated_envelope (hr : 0 < R) (hn : 0 < N) (hf : IntegrableOn f (box n R))
    {a : Tile n N → Space n → ℝ} (ha : ∀ j, IntegrableOn (a j) (cell R j))
    {L e : Tile n N → ℝ} (hu : IntegrableOn u (box n R))
    (h : ∀ j, ∀ᵐ x ∂volume.restrict (cell R j),
      |f x - a j x| ≤ L j * dist x (center R j) + e j + u x) :
    |(∫ x in box n R, f x) - ∑ j, ∫ x in cell R j, a j x| ≤
      midpoint R (fun j => L j * meanDist n (R/N) + e j) + ∫ x in box n R, u x := by
  rw [piecewise hr hn hf,← Finset.sum_sub_distrib]
  conv_rhs => rw [piecewise hr hn hu,midpoint,← Finset.sum_add_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro j _
  have hi := affine_int hr hn j (L j) (e j)
  have hj := hu.mono_set (cell_subset hr j)
  rw [← integral_sub (hf.mono_set (cell_subset hr j)) (ha j),
    ← affine_value hr hn, ← integral_add hi hj,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.add hj)
  simpa only [Real.norm_eq_abs,Pi.add_apply] using h j

theorem sharp_weighted (hr : 0 < R) (hn : 0 < N) (hf : IntegrableOn f (box n R))
    {L e : Tile n N → ℝ} (h : ∀ j : Tile n N, ∀ᵐ x ∂volume.restrict (cell R j),
      |f x - y j| ≤ L j * dist x (center R j) + e j) :
    |(∫ x in box n R, f x) - midpoint R y| ≤
      midpoint R (fun j => L j * meanDist n (R/N) + e j) := by
  have b := envelope hr hn hf (y:=y) (E:=fun j x => L j * dist x (center R j) + e j)
    (fun j => affine_int hr hn j _ _) h
  simpa only [affine_value hr hn,midpoint] using b

theorem sharp (hr : 0 < R) (hn : 0 < N) (hf : IntegrableOn f (box n R))
    {L ε : ℝ}
    (h : ∀ j : Tile n N, ∀ᵐ x ∂volume.restrict (cell R j),
      |f x - f (center R j)| ≤ L * dist x (center R j))
    (he : ∀ j, |f (center R j) - y j| ≤ ε) :
    |(∫ x in box n R, f x) - midpoint R y| ≤ (2*R)^n * (L * meanDist n (R/N) + ε) := by
  rw [← midpoint_const n hn]
  refine sharp_weighted hr hn hf (L:=fun _ => L) (e:=fun _ => ε) fun j => ?_
  filter_upwards [h j] with x hx
  exact (abs_sub_le _ (f (center R j)) _).trans (add_le_add hx (he j))

theorem lipschitz_int {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ x ∈ closedBall 0 R, ∀ z ∈ closedBall 0 R, |f x - f z| ≤ L*dist x z) :
    IntegrableOn f (closedBall 0 R) := by
  have c : LipschitzOnWith L.toNNReal f (closedBall 0 R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz
    rw [Real.dist_eq,Real.coe_toNNReal _ hl]
    exact h x hx z hz
  exact c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

theorem sharp_ball (hr : 0 < R) (hn : 0 < N) {L ε : ℝ} (hl : 0 ≤ L)
    (h : ∀ x ∈ closedBall 0 R, ∀ z ∈ closedBall 0 R, |f x - f z| ≤ L*dist x z)
    (he : ∀ j, |f (center R j) - y j| ≤ ε) :
    |(∫ x in closedBall 0 R, f x) - midpoint R y| ≤
      (2*R)^n * (L * meanDist n (R/N) + ε) := by
  rw [← setIntegral_congr_set (f:=f) (box_ball n hr.le)]
  refine sharp hr hn ((lipschitz_int hl h).mono_set (box_in_ball hr.le)) (fun j => ?_) he
  have sub : cell R j ⊆ closedBall 0 R := (cell_subset hr j).trans (box_in_ball hr.le)
  filter_upwards [ae_restrict_mem (cell_measurable R j)] with x hx
  exact h x (sub hx) _ (sub (center_mem hr hn j))

theorem sharp_univ (hr : 0 < R) (hn : 0 < N) (hz : ∀ x ∉ closedBall 0 R, f x = 0)
    {L ε : ℝ} (hl : 0 ≤ L)
    (h : ∀ x ∈ closedBall 0 R, ∀ z ∈ closedBall 0 R, |f x - f z| ≤ L*dist x z)
    (he : ∀ j, |f (center R j) - y j| ≤ ε) :
    |(∫ x, f x) - midpoint R y| ≤ (2*R)^n * (L * meanDist n (R/N) + ε) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact sharp_ball hr hn hl h he

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Optimal

variable {ι : Type*} [Fintype ι] {r s : ℝ}

/-- Distance to a finite set of query points, clipped at r. The extra
index ensures the same definition handles an empty set of queries. -/
def tent (r : ℝ) (p : ι → Space n) (x : Space n) :=
  (Finset.univ : Finset (Option ι)).inf' ⟨none, Finset.mem_univ _⟩
    (fun i => Option.elim i r (fun j => dist x (p j)))

theorem tent_le (r : ℝ) (p : ι → Space n) (x : Space n) : tent r p x ≤ r :=
  Finset.inf'_le (fun i => Option.elim i r (fun j => dist x (p j))) (Finset.mem_univ none)

theorem tent_le_dist (r : ℝ) (p : ι → Space n) (x : Space n) (j : ι) :
    tent r p x ≤ dist x (p j) :=
  Finset.inf'_le (fun i => Option.elim i r (fun j => dist x (p j))) (Finset.mem_univ (some j))

theorem le_tent (p : ι → Space n) (x : Space n) :
    s ≤ tent r p x ↔ s ≤ r ∧ ∀ j, s ≤ dist x (p j) := by
  refine ⟨fun h => ⟨h.trans (tent_le _ _ _),fun j => h.trans (tent_le_dist _ _ _ j)⟩,
    fun h => Finset.le_inf' _ _ ?_⟩
  rintro (_|j) _
  · exact h.1
  exact h.2 j

theorem tent_nonneg (hr : 0 ≤ r) (p : ι → Space n) (x : Space n) :
    0 ≤ tent r p x :=
  (le_tent p x).mpr ⟨hr,fun _ => dist_nonneg⟩

theorem tent_query (hr : 0 ≤ r) (p : ι → Space n) (j : ι) : tent r p (p j) = 0 :=
  le_antisymm (by simpa using tent_le_dist r p (p j) j) (tent_nonneg hr p _)

theorem tent_sub (r : ℝ) (p : ι → Space n) (x z : Space n) :
    tent r p x - tent r p z ≤ dist x z := by
  rw [sub_le_comm,le_tent]
  refine ⟨(sub_le_self _ dist_nonneg).trans (tent_le _ _ _), fun j => ?_⟩
  rw [sub_le_iff_le_add']
  exact (tent_le_dist r p x j).trans (dist_triangle _ _ _)

theorem tent_lip (r : ℝ) (p : ι → Space n) (x z : Space n) :
    |tent r p x - tent r p z| ≤ dist x z := by
  rw [abs_sub_le_iff]
  exact ⟨tent_sub r p x z, by rw [dist_comm];exact tent_sub r p z x⟩

theorem tent_cont (r : ℝ) (p : ι → Space n) : Continuous (tent r p) := by
  have h : LipschitzWith 1 (tent r p) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using tent_lip r p x z
  exact h.continuous

/-- The points may coincide, or lie outside the box. The restriction of
volume to the large cube is finite. -/
theorem tail_lb (hr : 0 ≤ R) (p : ι → Space n) (hs : s ∈ Ioc 0 r) :
    (2*R)^n - (Fintype.card ι:ℝ) * (2*s)^n ≤
      (volume.restrict (closedBall 0 R)).real {x | s ≤ tent r p x} := by
  let μ : Measure (Space n) := volume.restrict (closedBall 0 R)
  haveI : IsFiniteMeasure μ := ⟨by
    rw [show μ = _ from rfl,Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top⟩
  let U := {x | s ≤ tent r p x}
  let V := ⋃ j, ball (p j) s
  have h : (univ : Set (Space n)) ⊆ U ∪ V := by
    intro x _
    by_cases hv : x ∈ V
    · exact Or.inr hv
    exact Or.inl ((le_tent p x).mpr ⟨hs.2,fun j => le_of_not_gt fun hj =>
      hv (mem_iUnion.mpr ⟨j,hj⟩)⟩)
  have hl := (measureReal_mono (μ:=μ) h).trans (measureReal_union_le _ _)
  have hv : μ.real V ≤ (Fintype.card ι:ℝ) * (2*s)^n := by
    apply (measureReal_iUnion_fintype_le (μ:=μ) (fun j => ball (p j) s)).trans
    have b (j : ι) : μ.real (ball (p j) s) ≤ (2*s)^n := by
      dsimp only [μ]
      rw [measureReal_restrict_apply measurableSet_ball,← openBall_real (p j) hs.1]
      exact measureReal_mono inter_subset_left measure_ball_lt_top.ne
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => b j)
  have hz : μ.real univ = (2*R)^n := by
    dsimp only [μ]
    rw [measureReal_restrict_apply_univ,ball_real _ hr]
  rw [← hz,sub_le_iff_le_add]
  exact hl.trans (add_le_add_left hv _)

end Optimal

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Optimal

variable {ι : Type*} [Fintype ι] {r : ℝ}

theorem tail_int (R r : ℝ) (p : ι → Space n) :
    IntegrableOn (fun s => (volume.restrict (closedBall 0 R)).real
      {x | s ≤ tent r p x}) (Ioc 0 r) := by
  let μ : Measure (Space n) := volume.restrict (closedBall 0 R)
  haveI : IsFiniteMeasure μ := ⟨by
    rw [show μ = _ from rfl,Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top⟩
  have hm : Antitone (fun s => μ.real {x | s ≤ tent r p x}) :=
    fun _ _ h => measureReal_mono (fun _ hx => h.trans hx)
  have hi : IntegrableOn (fun _ => μ.real univ) (Ioc 0 r) :=
    continuous_const.integrableOn_Ioc
  refine Integrable.mono' hi hm.measurable.aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

/-- No configuration of at most N^n points can improve the integrated
distance to the regular grid. This already holds after truncation. -/
theorem tent_lb (hr : 0 < R) (hn : 0 < N) (hc : Fintype.card ι ≤ N^n)
    (p : ι → Space n) :
    (2*R)^n * meanDist n (R/N) ≤ ∫ x in closedBall 0 R, tent (R/N) p x := by
  have hi : IntegrableOn (tent (R/N) p) (closedBall 0 R) :=
    (tent_cont _ _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h0 : 0 ≤ R/(N:ℝ) := by positivity
  rw [Integrable.integral_eq_integral_Ioc_meas_le (M:=R/N) hi
    (Filter.Eventually.of_forall (tent_nonneg h0 p))
    (Filter.Eventually.of_forall (tent_le _ p))]
  have e : (N:ℝ)^n * (2*(R/N))^n = (2*R)^n := by
    rw [← mul_pow,← mul_div_assoc,mul_div_cancel₀ _ (show (N:ℝ) ≠ 0 by positivity)]
  have t := tail_integral n h0 ((N:ℝ)^n)
  rw [e] at t
  rw [← t]
  have hc' : (Fintype.card ι:ℝ) ≤ (N:ℝ)^n := by exact_mod_cast hc
  have hf : Continuous (fun s : ℝ => (2*R)^n - (N:ℝ)^n * (2*s)^n) :=
    continuous_const.sub (continuous_const.mul ((continuous_const.mul continuous_id').pow _))
  refine setIntegral_mono_on hf.integrableOn_Ioc (tail_int _ _ _) measurableSet_Ioc ?_
  intro s hs
  have hs' := hs.1
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hc' (by positivity)) _)
    (tail_lb hr.le p hs)

end Optimal

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Optimal
variable {ι : Type*} {L ε b : ℝ}

/-- Worst case guarantee for a deterministic query rule under bounded
pointwise uncertainty. A query point may depend on the reading vector.
In particular this permits a sequential rule depending on earlier readings.
No measurability, linearity or sign condition is imposed on the estimator. -/
def Valid (R L ε b : ℝ) (q : (ι → ℝ) → ι → Space n) (a : (ι → ℝ) → ℝ) :=
  ∀ f : Space n → ℝ, (∀ x ∈ closedBall 0 R, ∀ z ∈ closedBall 0 R,
    |f x - f z| ≤ L * dist x z) → ∀ y : ι → ℝ,
    (∀ j, |f (q y j) - y j| ≤ ε) → |(∫ x in closedBall 0 R, f x) - a y| ≤ b

theorem midpoint_valid (n : ℕ) (hr : 0 < R) (hn : 0 < N) (hl : 0 ≤ L) (ε : ℝ) :
    Valid (ι:=Tile n N) R L ε ((2*R)^n * (L * meanDist n (R/N) + ε))
      (fun _ => center R) (midpoint R) :=
  fun _ h _ he => sharp_ball hr hn hl h he

variable [Fintype ι]

/-- At the all-zero readings, opposite signs of the same tent cannot
be distinguished. Its integral gives a lower bound for every estimator. -/
theorem minimax_lb (hr : 0 < R) (hn : 0 < N) (hl : 0 ≤ L) (he : 0 ≤ ε)
    (hc : Fintype.card ι ≤ N^n) {q : (ι → ℝ) → ι → Space n} {a : (ι → ℝ) → ℝ}
    (hv : Valid R L ε b q a) :
    (2*R)^n * (L * meanDist n (R/N) + ε) ≤ b := by
  let p := q 0
  let f := fun x => L * tent (R/N) p x + ε
  have hp : 0 ≤ R/(N:ℝ) := by positivity
  have hf (x z : Space n) : |f x - f z| ≤ L * dist x z := by
    rw [show f x - f z = L * (tent (R/N) p x - tent (R/N) p z) by dsimp [f];ring,
      abs_mul,abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (tent_lip _ _ _ _) hl
  have hq (j : ι) : f (q 0 j) = ε := by
    change L * tent (R/N) p (p j) + ε = ε
    rw [tent_query hp,mul_zero,zero_add]
  have e₁ := hv f (fun x _ z _ => hf x z) 0
    (fun j => by rw [hq,Pi.zero_apply,sub_zero,abs_of_nonneg he])
  have e₂ := hv (fun x => -f x)
    (fun x _ z _ => by rw [neg_sub_neg,abs_sub_comm];exact hf _ _) 0
    (fun j => by simp only [hq,Pi.zero_apply,sub_zero,abs_neg,abs_of_nonneg he,le_refl])
  rw [integral_neg] at e₂
  have ha : (∫ x in closedBall 0 R, f x) ≤ b := by
    linarith only [(abs_le.mp e₁).2, (abs_le.mp e₂).1]
  have hi : IntegrableOn (tent (R/N) p) (closedBall 0 R) :=
    (tent_cont _ _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hi' : IntegrableOn (fun _ => ε) (closedBall (0:Space n) R) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  dsimp only [f] at ha
  rw [integral_add (hi.const_mul _) hi',integral_const_mul,
    setIntegral_const,smul_eq_mul,ball_real _ hr.le] at ha
  apply le_trans _ ha
  rw [mul_add,mul_left_comm]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (tent_lb hr hn hc p) hl) _

/-- Exact optimal worst case radius on the sup ball with N^n samples.
The lower bound covers a larger family of rules than the exhibited midpoint
formula. The result includes zero noise and vanishing Lipschitz constant. -/
theorem minimax_iff (n : ℕ) (hr : 0 < R) (hn : 0 < N) (hl : 0 ≤ L) (he : 0 ≤ ε) :
    (∃ q : (Tile n N → ℝ) → Tile n N → Space n, ∃ a, Valid R L ε b q a) ↔
      (2*R)^n * (L * meanDist n (R/N) + ε) ≤ b := by
  constructor
  · rintro ⟨q,a,h⟩
    exact minimax_lb hr hn hl he (by simp [Tile,Fintype.card_fun]) h
  intro h
  exact ⟨fun _ => center R,midpoint R,fun f hf y hy =>
    (midpoint_valid n hr hn hl ε f hf y hy).trans h⟩

end Optimal

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


def sharpBoundQ (n N : ℕ) (r L ε : ℚ) := boundQ n N r (L * (n/(n+1):ℚ)) ε
def sharpCountQ (n : ℕ) (r L ε τ : ℚ) := countQ n r (L * (n/(n+1):ℚ)) ε τ

variable {r L ε τ : ℚ} {f : Space n → ℝ} {g : (Fin n → ℚ) → ℚ}

theorem sharpBound_cast (n N : ℕ) (r L ε : ℚ) : (sharpBoundQ n N r L ε:ℝ) =
    (2*(r:ℝ))^n * ((L:ℝ) * meanDist n (r/N) + ε) := by
  rw [sharpBoundQ,bound_cast]
  simp [meanDist,mul_assoc]

theorem sharpCount_pos (n : ℕ) (r L ε τ : ℚ) : 0 < sharpCountQ n r L ε τ :=
  count_pos _ _ _ _ _

theorem sharpCount_iff (n : ℕ) (hr : 0 < r) (hn : 0 < N) (hl : 0 ≤ L)
    (ht : (2*r)^n * ε < τ) :
    sharpBoundQ n N r L ε < τ ↔ sharpCountQ n r L ε τ ≤ N :=
  count_iff n hr hn (by positivity) ht

theorem sharpCount_spec (n : ℕ) (hr : 0 < r) (hl : 0 ≤ L)
    (ht : (2*r)^n * ε < τ) : sharpBoundQ n (sharpCountQ n r L ε τ) r L ε < τ :=
  (sharpCount_iff n hr (sharpCount_pos _ _ _ _ _) hl ht).mpr le_rfl

theorem sharp_rational (hr : 0 < r) (hn : 0 < N)
    (hf : IntegrableOn f (closedBall 0 r))
    (h : ∀ j : Tile n N, ∀ᵐ x ∂volume.restrict (cell r j),
      |f x - f (center r j)| ≤ (L:ℝ) * dist x (center r j))
    (he : ∀ j : Tile n N,
      |f (toSpace (centerQ r j)) - (g (centerQ r j):ℝ)| ≤ (ε:ℝ)) :
    |(∫ x in closedBall 0 r, f x) - (estimateQ r N g:ℝ)| ≤
      (sharpBoundQ n N r L ε:ℝ) := by
  have hp := Rat.cast_pos (K:=ℝ) |>.mpr hr
  rw [estimateQ,midpoint_cast,sharpBound_cast,← setIntegral_congr_set (f:=f) (box_ball n hp.le)]
  refine sharp hp hn (hf.mono_set (box_in_ball hp.le)) h ?_
  simpa only [center_cast] using he

theorem sharp_rational_univ (hr : 0 < r) (hn : 0 < N) (hl : 0 ≤ L)
    (hz : ∀ x ∉ closedBall 0 r, f x = 0)
    (h : ∀ x ∈ closedBall 0 r, ∀ z ∈ closedBall 0 r, |f x - f z| ≤ (L:ℝ)*dist x z)
    (he : ∀ j : Tile n N,
      |f (toSpace (centerQ r j)) - (g (centerQ r j):ℝ)| ≤ (ε:ℝ)) :
    |(∫ x, f x) - (estimateQ r N g:ℝ)| ≤ (sharpBoundQ n N r L ε:ℝ) := by
  rw [estimateQ,midpoint_cast,sharpBound_cast]
  refine sharp_univ (Rat.cast_pos.mpr hr) hn hz (Rat.cast_nonneg.mpr hl) h ?_
  simpa only [center_cast] using he

/-- The rational count criterion is necessary and sufficient among all
deterministic rules with a perfect-power sample budget and a uniform
strict margin below the target. It includes the irreducible noise floor. -/
theorem feasible_iff (n : ℕ) (hr : 0 < r) (hn : 0 < N) (hl : 0 ≤ L) (he : 0 ≤ ε) :
    (∃ b : ℝ, b < τ ∧ ∃ q : (Tile n N → ℝ) → Tile n N → Space n,
      ∃ a, Optimal.Valid r L ε b q a) ↔
      (2*r)^n * ε < τ ∧ sharpCountQ n r L ε τ ≤ N := by
  have hp : 0 < (r:ℝ) := Rat.cast_pos.mpr hr
  have hv (b : ℝ) := Optimal.minimax_iff (b:=b) n hp hn
    (Rat.cast_nonneg.mpr hl) (Rat.cast_nonneg.mpr he)
  have eq : ∀ b : ℝ, (∃ q : (Tile n N → ℝ) → Tile n N → Space n,
      ∃ a, Optimal.Valid r L ε b q a) ↔ (sharpBoundQ n N r L ε:ℝ) ≤ b := by
    intro b
    rw [sharpBound_cast]
    exact hv b
  constructor
  · rintro ⟨b,hb,h⟩
    have ht : sharpBoundQ n N r L ε < τ := Rat.cast_lt.mp (((eq b).mp h).trans_lt hb)
    have hc : (2*r)^n * ε < τ := by
      apply lt_of_le_of_lt _ ht
      unfold sharpBoundQ boundQ
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    exact ⟨hc,(sharpCount_iff n hr hn hl hc).mp ht⟩
  rintro ⟨hc,h⟩
  exact ⟨_,Rat.cast_lt.mpr ((sharpCount_iff n hr hn hl hc).mpr h),(eq _).mpr le_rfl⟩

end Kasumi.Quadrature

end

#print axioms Kasumi.Quadrature.ball_real
#print axioms Kasumi.Quadrature.openBall_real
#print axioms Kasumi.Quadrature.tail_integral
#print axioms Kasumi.Quadrature.dist_tail
#print axioms Kasumi.Quadrature.moment
#print axioms Kasumi.Quadrature.cell_moment
#print axioms Kasumi.Quadrature.affine_int
#print axioms Kasumi.Quadrature.affine_value
#print axioms Kasumi.Quadrature.integrated_envelope
#print axioms Kasumi.Quadrature.sharp_weighted
#print axioms Kasumi.Quadrature.sharp
#print axioms Kasumi.Quadrature.lipschitz_int
#print axioms Kasumi.Quadrature.sharp_ball
#print axioms Kasumi.Quadrature.sharp_univ
#print axioms Kasumi.Quadrature.Optimal.tent_le
#print axioms Kasumi.Quadrature.Optimal.tent_le_dist
#print axioms Kasumi.Quadrature.Optimal.le_tent
#print axioms Kasumi.Quadrature.Optimal.tent_nonneg
#print axioms Kasumi.Quadrature.Optimal.tent_query
#print axioms Kasumi.Quadrature.Optimal.tent_sub
#print axioms Kasumi.Quadrature.Optimal.tent_lip
#print axioms Kasumi.Quadrature.Optimal.tent_cont
#print axioms Kasumi.Quadrature.Optimal.tail_lb
#print axioms Kasumi.Quadrature.Optimal.tail_int
#print axioms Kasumi.Quadrature.Optimal.tent_lb
#print axioms Kasumi.Quadrature.Optimal.midpoint_valid
#print axioms Kasumi.Quadrature.Optimal.minimax_lb
#print axioms Kasumi.Quadrature.Optimal.minimax_iff
#print axioms Kasumi.Quadrature.sharpBound_cast
#print axioms Kasumi.Quadrature.sharpCount_pos
#print axioms Kasumi.Quadrature.sharpCount_iff
#print axioms Kasumi.Quadrature.sharpCount_spec
#print axioms Kasumi.Quadrature.sharp_rational
#print axioms Kasumi.Quadrature.sharp_rational_univ
#print axioms Kasumi.Quadrature.feasible_iff
