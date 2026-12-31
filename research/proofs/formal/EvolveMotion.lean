import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Kinematics under a prescribed Eulerian velocity. Labels may range over a
continuum or over a particle cloud. Error bounds for images use a two-sided
initial cover, allowing different labels and different cardinalities. -/
noncomputable section
namespace Kasumi.EvolveMotion
open Set Metric Real
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I J : Type*} {a b c t δ ε η : ℝ} {K : ℝ≥0}
  {v w : ℝ → E → E} {x y d : ℝ → E}

/-- Spatial Lipschitz control is needed only during the modeled interval. -/
def Spatial (v : ℝ → E → E) (K : ℝ≥0) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, LipschitzWith K (v t)

/-- An exact material trajectory, including the two one-sided endpoints. -/
def Track (v : ℝ → E → E) (a b : ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt x (v t (x t)) (Icc a b) t

/-- The right derivative allows continuous piecewise smooth reconstructions. -/
structure Approx (v : ℝ → E → E) (a b : ℝ) (y d : ℝ → E) (ε : ℝ) : Prop where
  cont : ContinuousOn y (Icc a b)
  deriv : ∀ t ∈ Ico a b, HasDerivWithinAt y (d t) (Ici t) t
  residual : ∀ t ∈ Ico a b, dist (d t) (v t (y t)) ≤ ε

theorem restrict (hx : Track v a b x) (hc : c ≤ b) : Track v a c x :=
  fun t ht => (hx t (Icc_subset_Icc_right hc ht)).mono (Icc_subset_Icc_right hc)

theorem exact_track (hx : Track v a b x) :
    Approx v a b x (fun t => v t (x t)) 0 :=
  ⟨fun t ht => (hx t ht).continuousWithinAt,
   fun t ht => (hx t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
     (Icc_mem_nhdsGE_of_mem ht),
   fun _ _ => (dist_self _).le⟩

/-- An Eulerian velocity error need only be known on the computed path. -/
theorem change_velocity (hy : Approx w a b y d ε)
    (hw : ∀ t ∈ Ico a b, dist (w t (y t)) (v t (y t)) ≤ η) :
    Approx v a b y d (ε + η) :=
  ⟨hy.cont, hy.deriv, fun t ht => (dist_triangle _ _ _).trans
    (add_le_add (hy.residual t ht) (hw t ht))⟩

theorem error (hv : Spatial v K a b) (hx : Track v a b x)
    (hy : Approx v a b y d ε) (h0 : dist (x a) (y a) ≤ δ) (ht : t ∈ Icc a b) :
    dist (x t) (y t) ≤ gronwallBound δ K ε (t-a) := by
  have h := exact_track hx
  have hu (t : ℝ) (ht : t ∈ Ico a b) : LipschitzOnWith K (v t) univ :=
    (hv t (Ico_subset_Icc_self ht)).lipschitzOnWith
  simpa only [zero_add] using
    dist_le_of_approx_trajectories_ODE_of_mem hu h.cont h.deriv h.residual
      (fun _ _ => trivial) hy.cont hy.deriv hy.residual (fun _ _ => trivial) h0 t ht

/-- A uniform certificate for all particles and times with matching labels. -/
theorem label_error {X Y D : I → ℝ → E} (hv : Spatial v K a b)
    (hx : ∀ i, Track v a b (X i)) (hy : ∀ i, Approx v a b (Y i) (D i) ε)
    (h0 : ∀ i, dist (X i a) (Y i a) ≤ δ) :
    ∀ i, ∀ t ∈ Icc a b, dist (X i t) (Y i t) ≤ gronwallBound δ K ε (t-a) :=
  fun i _ ht => error hv (hx i) (hy i) (h0 i) ht

theorem forward (hv : Spatial v K a b) (hx : Track v a b x) (hy : Track v a b y)
    (ht : t ∈ Icc a b) :
    dist (x t) (y t) ≤ dist (x a) (y a) * exp (K * (t-a)) := by
  simpa only [gronwallBound_ε0] using error hv hx (exact_track hy) le_rfl ht

theorem unique (hv : Spatial v K a b) (hx : Track v a b x) (hy : Track v a b y)
    (h0 : x a = y a) : EqOn x y (Icc a b) := by
  intro t ht
  apply dist_le_zero.mp
  simpa only [h0, dist_self, zero_mul] using forward hv hx hy ht

def reversed (v : ℝ → E → E) : ℝ → E → E := fun t x => -v (-t) x

omit [NormedSpace ℝ E] in
theorem spatial_reverse (hv : Spatial v K a b) : Spatial (reversed v) K (-b) (-a) :=
  fun t ht => (hv (-t) ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩).neg

theorem track_reverse (hx : Track v a b x) : Track (reversed v) (-b) (-a) (x ∘ Neg.neg) := by
  have hm : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) :=
    fun _ ht => ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
  intro s hs
  simpa only [neg_smul, one_smul, Function.comp_apply, reversed] using
    (hx (-s) (hm hs)).scomp s (hasDerivAt_neg s).hasDerivWithinAt hm

theorem backward (hv : Spatial v K a b) (hx : Track v a b x) (hy : Track v a b y)
    (ht : t ∈ Icc a b) :
    dist (x a) (y a) ≤ dist (x t) (y t) * exp (K * (t-a)) := by
  have hu : Spatial v K a t := fun s hs => hv s (Icc_subset_Icc_right ht.2 hs)
  have h := forward (spatial_reverse hu) (track_reverse (restrict hx ht.2))
    (track_reverse (restrict hy ht.2)) (right_mem_Icc.mpr (neg_le_neg ht.1))
  simpa only [Function.comp_apply, neg_neg, neg_sub_neg] using h

theorem separation (hv : Spatial v K a b) (hx : Track v a b x) (hy : Track v a b y)
    (ht : t ∈ Icc a b) :
    dist (x a) (y a) * exp (-(K * (t-a))) ≤ dist (x t) (y t) := by
  rw [exp_neg, mul_inv_le_iff₀ (exp_pos _)]
  exact backward hv hx hy ht

theorem no_crossing {X : I → ℝ → E} (hv : Spatial v K a b)
    (hx : ∀ i, Track v a b (X i)) (h0 : Function.Injective (fun i => X i a))
    (ht : t ∈ Icc a b) : Function.Injective (fun i => X i t) := by
  intro i j hij
  apply h0
  apply dist_le_zero.mp
  change X i t = X j t at hij
  simpa only [hij, dist_self, zero_mul] using backward hv (hx i) (hx j) ht

/-- The reconstructed cloud has a certified separation margin even when
its residual prevents an exact nonintersection statement. -/
theorem computed_separation {X Y D : I → ℝ → E} (hv : Spatial v K a b)
    (hx : ∀ i, Track v a b (X i)) (hy : ∀ i, Approx v a b (Y i) (D i) ε)
    (h0 : ∀ i, dist (X i a) (Y i a) ≤ δ) (i j : I) (ht : t ∈ Icc a b) :
    dist (X i a) (X j a) * exp (-(K * (t-a))) - 2 * gronwallBound δ K ε (t-a)
      ≤ dist (Y i t) (Y j t) := by
  have he := label_error hv hx hy h0
  have h := (separation hv (hx i) (hx j) ht).trans
    (dist_triangle4_right _ _ (Y i t) (Y j t))
  linarith only [h, he i t ht, he j t ht]

/-- Every point of the initial image has a partner. This is directed. -/
def Covers (X : I → ℝ → E) (Y : J → ℝ → E) (a δ : ℝ) : Prop :=
  ∀ i, ∃ j, dist (X i a) (Y j a) ≤ δ

def shape (X : I → ℝ → E) (t : ℝ) : Set E := range fun i => X i t

variable {X : I → ℝ → E} {Y D : J → ℝ → E}

/-- The witnesses can be fixed at initial time for the entire interval. -/
theorem covers (hv : Spatial v K a b) (hx : ∀ i, Track v a b (X i))
    (hy : ∀ j, Approx v a b (Y j) (D j) ε)
    (hxy : Covers X Y a δ) (hyx : Covers Y X a δ) :
    (∀ i, ∃ j, ∀ t ∈ Icc a b, dist (X i t) (Y j t) ≤ gronwallBound δ K ε (t-a)) ∧
    (∀ j, ∃ i, ∀ t ∈ Icc a b, dist (Y j t) (X i t) ≤ gronwallBound δ K ε (t-a)) := by
  constructor
  · intro i
    obtain ⟨j, hij⟩ := hxy i
    exact ⟨j, fun _ ht => error hv (hx i) (hy j) hij ht⟩
  intro j
  obtain ⟨i, hji⟩ := hyx j
  rw [dist_comm] at hji
  exact ⟨i, fun _ ht => (dist_comm _ _).trans_le (error hv (hx i) (hy j) hji ht)⟩

/-- An extended Hausdorff estimate, also meaningful on unbounded sets. -/
theorem shape_edist (hv : Spatial v K a b) (hx : ∀ i, Track v a b (X i))
    (hy : ∀ j, Approx v a b (Y j) (D j) ε)
    (hxy : Covers X Y a δ) (hyx : Covers Y X a δ) (ht : t ∈ Icc a b) :
    EMetric.hausdorffEdist (shape X t) (shape Y t) ≤
      ENNReal.ofReal (gronwallBound δ K ε (t-a)) := by
  obtain ⟨hf, hg⟩ := covers hv hx hy hxy hyx
  apply EMetric.hausdorffEdist_le_of_mem_edist
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hij⟩ := hf i
    exact ⟨_, ⟨j, rfl⟩, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hij t ht)⟩
  rintro _ ⟨j, rfl⟩
  obtain ⟨i, hji⟩ := hg j
  exact ⟨_, ⟨i, rfl⟩, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hji t ht)⟩

theorem radius_nonneg (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (K : ℝ≥0) (ht : a ≤ t) :
    0 ≤ gronwallBound δ K ε (t-a) := by
  have ha := sub_nonneg.mpr ht
  by_cases hk : (K : ℝ) = 0
  · rw [hk, gronwallBound_K0]
    exact add_nonneg hδ (mul_nonneg hε ha)
  rw [gronwallBound_of_K_ne_0 hk]
  exact add_nonneg (mul_nonneg hδ (exp_nonneg _)) (mul_nonneg (div_nonneg hε K.coe_nonneg)
    (sub_nonneg.mpr (one_le_exp (mul_nonneg K.coe_nonneg ha))))

theorem shape_error (hv : Spatial v K a b) (hx : ∀ i, Track v a b (X i))
    (hy : ∀ j, Approx v a b (Y j) (D j) ε)
    (hxy : Covers X Y a δ) (hyx : Covers Y X a δ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (ht : t ∈ Icc a b) :
    hausdorffDist (shape X t) (shape Y t) ≤ gronwallBound δ K ε (t-a) :=
  ENNReal.toReal_le_of_le_ofReal (radius_nonneg hδ hε K ht.1)
    (shape_edist hv hx hy hxy hyx ht)

end Kasumi.EvolveMotion
#print axioms Kasumi.EvolveMotion.restrict
#print axioms Kasumi.EvolveMotion.exact_track
#print axioms Kasumi.EvolveMotion.change_velocity
#print axioms Kasumi.EvolveMotion.error
#print axioms Kasumi.EvolveMotion.label_error
#print axioms Kasumi.EvolveMotion.forward
#print axioms Kasumi.EvolveMotion.unique
#print axioms Kasumi.EvolveMotion.spatial_reverse
#print axioms Kasumi.EvolveMotion.track_reverse
#print axioms Kasumi.EvolveMotion.backward
#print axioms Kasumi.EvolveMotion.separation
#print axioms Kasumi.EvolveMotion.no_crossing
#print axioms Kasumi.EvolveMotion.computed_separation
#print axioms Kasumi.EvolveMotion.covers
#print axioms Kasumi.EvolveMotion.shape_edist
#print axioms Kasumi.EvolveMotion.radius_nonneg
#print axioms Kasumi.EvolveMotion.shape_error
