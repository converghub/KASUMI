import GeneralGraphDensity

/-! Smooth one-sided cutoffs converge to the indicators of the two open cells.
Their derivatives concentrate with opposite signs on the common graph. -/
noncomputable section
namespace Kasumi.General.MovingGraph
open Coupled MeasureTheory Filter
open Impact.Atlas hiding Test
open scoped Topology

variable (g : Graph)

theorem trace_cont (s : ℝ) {F : Scalar} (h : Continuous F) :
    Trace g s F (fun y => F (face g y)) := by
  refine Eventually.of_forall fun y => ?_
  have hc : Continuous (fun t => F (offset g y (s*t))) :=
    h.comp ((offset_cont g y).comp (continuous_const.mul continuous_id))
  simpa only [mul_zero, offset_zero] using
    (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

theorem scalar_trace {s : ℝ} (hs : Sign s) (k : Slot) {f : Scalar}
    (hf : Test (geometry g).zone f) :
    Tendsto (fun n => ∫ x, dx k (cut g s n) x * f x) atTop
      (𝓝 (s * ∫ y, pull g k f y)) := by
  let F : Scalar := fun x => dx k (level g) x * f x
  have hc : Continuous F := (normal_cont g k).mul hf.smooth.continuous
  have lim := (concentration g s F hs (nice hc) hf.compact.mul_left
    (trace_cont g s hc)).const_mul s
  apply lim.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [F, cut_deriv, mul_assoc]

def mask (n : ℕ) (c : Bool) := cut g (sideSign c) n

theorem diffuse (hn : g.n ≠ 0) : Diffuse (geometry g) (mask g) := by
  refine ⟨fun c => (cells_open g c).measurableSet, fun n c => cut_smooth _ _ _,
    fun n c => Eventually.of_forall fun x => cut_range _ _ _ _, ?_, ?_⟩
  · intro c
    refine Eventually.of_forall fun x => ?_
    simpa only [mul_one] using cut_limit g (sideSign c) x 1
  intro k f hf
  refine ⟨edge_finite g hn k hf, ?_⟩
  rw [edge_integral g hn k hf]
  have a := scalar_trace g (s := 1) (Or.inl rfl) k (hf true)
  have b := scalar_trace g (s := -1) (Or.inr rfl) k (hf false)
  simpa only [Fintype.sum_bool, mask, sideSign, if_true, Bool.false_eq_true,
    if_false, one_mul, neg_one_mul, sub_eq_add_neg] using a.add b

theorem variation (hn : g.n ≠ 0) : Variation (geometry g) :=
  diffuse_variation (diffuse g hn)

theorem realization (hn : g.n ≠ 0) :
    Variation (geometry g) ∧
    (∀ᵐ x ∂volume.restrict (geometry g).zone, ∃! c, x ∈ (geometry g).cell c) ∧
    ∀ y, (∑ j, (geometry g).normal y j * (geometry g).normal y j) = 1 :=
  ⟨variation g hn, cover g, unit g hn⟩

/-- A space-time path staying on the graph has the claimed normal velocity
when its time component advances at unit speed. -/
theorem normal_speed (hn : g.n ≠ 0) {z : ℝ → X} {v : X} {t : ℝ} {y : Vec}
    (path : HasDerivAt z v t) (clock : v 0 = 1) (here : z t = face g y)
    (inside : ∀ᶠ r in 𝓝 t, level g (z r) = 0) :
    ∑ j, (geometry g).normal y j * v j.succ = (geometry g).speed y := by
  have h := ((level_smooth g).differentiable le_rfl (z t)).hasFDerivAt.comp_hasDerivAt t path
  have hz := h.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq inside)
  have expand : ∑ k, v k • basis k = v := by
    funext i
    simp [Finset.sum_apply, basis, Pi.single_apply, mul_ite]
  have eq : ∑ k, slope g k y * v k = 0 := by
    rw [here] at hz
    conv_rhs => rw [← hz, ← expand]
    simp only [map_sum, map_smul, smul_eq_mul, slope, dx, mul_comm]
  rw [Fin.sum_univ_succ, clock, mul_one] at eq
  simp only [geometry, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [← neg_div, div_left_inj' (jac_pos g hn y).ne']
  exact eq_neg_of_add_eq_zero_right eq

end Kasumi.General.MovingGraph
#print axioms Kasumi.General.MovingGraph.trace_cont
#print axioms Kasumi.General.MovingGraph.scalar_trace
#print axioms Kasumi.General.MovingGraph.diffuse
#print axioms Kasumi.General.MovingGraph.variation
#print axioms Kasumi.General.MovingGraph.realization
#print axioms Kasumi.General.MovingGraph.normal_speed
