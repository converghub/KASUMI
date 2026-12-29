import ImpactCoarseVelocity

/-! Measurable finite meshes can be skew, disconnected or nonnested.
Tags are only a proof device. The projected state uses volume integrals,
never these point values. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Filter Finset
open scoped Topology

structure Mesh (C : Type*) where
  cell : Vec → C
  measurable : ∀ i, MeasurableSet {p | cell p = i}
  tag : C → Vec

variable {C : Type*} (M : Mesh C) (μ : Measure Vec)

def pieces (i : C) := μ.restrict {p | M.cell p = i}
def representative (p : Vec) := M.tag (M.cell p)
def comparison (f : Frame) (k : Axis) (p : Vec) :=
  centered f k (f.v k (representative M p)) p

theorem partition [Fintype C] : μ = ∑ j, pieces M μ j := by
  let E := fun i => {p : Vec | M.cell p = i}
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
  have hc : ⋃ i, E i = Set.univ :=
    Set.eq_univ_of_forall fun p => Set.mem_iUnion.mpr ⟨M.cell p,rfl⟩
  have he := Measure.restrict_iUnion (μ := μ) hd M.measurable
  rwa [hc,Measure.restrict_univ,Measure.sum_fintype] at he

theorem tag_eq (i : C) : ∀ᵐ p ∂pieces M μ i, representative M p = M.tag i := by
  filter_upwards [ae_restrict_mem (M.measurable i)] with p hp
  exact congrArg M.tag hp

variable {μ} {f : Frame}

theorem comparison_eq (k : Axis) (i : C) :
    comparison M f k =ᵐ[pieces M μ i] centered f k (f.v k (M.tag i)) := by
  filter_upwards [tag_eq M μ i] with p hp
  rw [comparison,hp]

theorem comparison_integrable [Fintype C] (h : Moments f μ) (k : Axis) :
    Integrable (comparison M f k) μ := by
  rw [partition M μ,integrable_finset_sum_measure]
  intro i _
  exact (centered_integrable (moments_piece h (partition M μ) i) k _).congr
    (comparison_eq M k i).symm

theorem comparison_upper [Fintype C] (h : Moments f μ) (k : Axis) :
    (∑ i, variance f (pieces M μ i) k) ≤ ∫ p, comparison M f k p ∂μ := by
  rw [partition_integral (partition M μ) (comparison_integrable M h k)]
  apply sum_le_sum
  intro i _
  have hm := moments_piece h (partition M μ) i
  rw [integral_congr_ae (comparison_eq M k i),parallel_axis hm]
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (mass_nonneg hm) (sq_nonneg _)) zero_le_two)

theorem comparison_lower [Fintype C] (h : Moments f μ) (k : Axis) :
    0 ≤ ∑ i, variance f (pieces M μ i) k :=
  sum_nonneg fun i _ => variance_nonneg (moments_piece h (partition M μ) i) k

theorem comparison_bound {s : Set Vec} (h : Moments f μ) (hs : ∀ᵐ p ∂μ, p ∈ s)
    (ht : ∀ i, M.tag i ∈ s) (k : Axis) {A : ℝ} (ha : ∀ p ∈ s, |f.v k p| ≤ A) :
    ∀ᵐ p ∂μ, ‖comparison M f k p‖ ≤ f.ρ p * (2*A)^2 / 2 := by
  filter_upwards [h.positive,hs] with p hp hmem
  have hb : |f.v k p - f.v k (representative M p)| ≤ 2*A := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (ha p hmem) (ha _ (ht _)))
  rw [Real.norm_eq_abs,comparison,centered,abs_of_nonneg
    (div_nonneg (mul_nonneg hp.le (sq_nonneg _)) zero_le_two)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr (hb.trans (le_abs_self _))) hp.le) zero_le_two

variable {J : ℕ → Type*} (G : ∀ n, Mesh (J n))

def Shrinks (μ : Measure Vec) :=
  ∀ᵐ p ∂μ, Tendsto (fun n => representative (G n) p) atTop (𝓝 p)

theorem shrinks_by_size {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hm : ∀ᵐ p ∂μ, ∀ n, dist (representative (G n) p) p ≤ h n) : Shrinks G μ := by
  filter_upwards [hm] with p hp
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => dist_nonneg) hp

variable [∀ n, Fintype (J n)]

theorem variance_vanishes (h : Moments f μ) {s : Set Vec} (hs : ∀ᵐ p ∂μ, p ∈ s)
    (ht : ∀ n i, (G n).tag i ∈ s) (hg : Shrinks G μ) (k : Axis)
    (hc : ∀ᵐ p ∂μ, ContinuousAt (f.v k) p)
    (hb : ∃ A : ℝ, ∀ p ∈ s, |f.v k p| ≤ A) :
    Tendsto (fun n => ∑ i, variance f (pieces (G n) μ i) k) atTop (𝓝 0) := by
  obtain ⟨A,ha⟩ := hb
  have hv : ∀ᵐ p ∂μ, Tendsto (fun n => comparison (G n) f k p) atTop (𝓝 0) := by
    filter_upwards [hc,hg] with p hp hq
    have he := hp.tendsto.comp hq
    have hx := (((he.const_sub (f.v k p)).pow 2).const_mul (f.ρ p)).div_const 2
    simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div] using hx
  have hi := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun n => comparison (G n) f k) (f := fun _ => (0:ℝ))
    (fun p => f.ρ p * (2*A)^2 / 2)
    (fun n => (comparison_integrable (G n) h k).aestronglyMeasurable)
    ((h.density.mul_const _).div_const _) (fun n => comparison_bound (G n) h hs (ht n) k ha) hv
  rw [integral_zero] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun n => comparison_lower (G n) h k) (fun n => comparison_upper (G n) h k)

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.partition
#print axioms Kasumi.Impact.Coarse.tag_eq
#print axioms Kasumi.Impact.Coarse.comparison_eq
#print axioms Kasumi.Impact.Coarse.comparison_integrable
#print axioms Kasumi.Impact.Coarse.comparison_upper
#print axioms Kasumi.Impact.Coarse.comparison_lower
#print axioms Kasumi.Impact.Coarse.comparison_bound
#print axioms Kasumi.Impact.Coarse.shrinks_by_size
#print axioms Kasumi.Impact.Coarse.variance_vanishes
