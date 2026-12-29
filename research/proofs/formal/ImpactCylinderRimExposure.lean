import ImpactCylinderRimRank

/-! Every sufficiently small data box corresponds to physical states,
with common observed Mach, curl and mechanical net fluxes. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open scoped Topology

def decoderMap (p : ℝ) : Channels →ₗ[ℝ] Channels where
  toFun := recoverHeat p
  map_add' := by
    intro x y
    funext j
    simp [recoverHeat,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro t x
    funext j
    simp [recoverHeat,mul_left_comm (heatWeights p _ _) t,Finset.mul_sum]

theorem heat_right_inverse (s : Channels) {p : ℝ} (hp : 0 < p) :
    forwardHeat p (recoverHeat p s) = s := by
  have hs : Function.Surjective (decoderMap p) := fun x => ⟨_,heat_inverse x hp.ne'⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hs
  exact hi (heat_inverse _ hp.ne')

def target (w x : Channels) := ∑ i, w i * x i

theorem target_add (w x y : Channels) :
    target w (x+y) = target w x + target w y := by
  simp [target,mul_add,Finset.sum_add_distrib]

theorem target_sub (w x y : Channels) :
    target w (x-y) = target w x - target w y := by
  simp [target,mul_sub,Finset.sum_sub_distrib]

def worstSign (p : ℝ) (w d : Channels) : Channels :=
  fun i => if 0 ≤ sensitivity p w i then d i else -d i

theorem sign_size (p : ℝ) (w : Channels) {d : Channels} (hd : 0 ≤ d) (i : Fin 5) :
    |worstSign p w d i| = d i := by
  unfold worstSign
  split <;> simp [abs_of_nonneg (hd i : 0 ≤ d i)]

theorem worst_exact (p : ℝ) (w d : Channels) :
    target w (recoverHeat p (worstSign p w d)) = noiseCost p w d := by
  rw [target,dual_heat,noiseCost]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold worstSign
  split
  · rename_i h
    rw [abs_of_nonneg h]
  rename_i h
  rw [abs_of_neg (lt_of_not_ge h),neg_mul,mul_neg]

variable {r c} {p a b T : ℝ} (hp : 0 < p)

theorem exposure (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Channels, (∀ i, |s i - capture p hp r f c v T a b i| ≤ δ) →
      ∃ q g, Alternative r f c v T q g ∧ capture p hp q g c v T a b = s := by
  let u := capture p hp r f c v T a b
  have hc : Continuous (decoderMap p) := (decoderMap p).continuous_of_finiteDimensional
  have he : decoderMap p u = physicalChannels (report r f c v T a b) := by
    change recoverHeat p (capture p hp r f c v T a b) = _
    rw [measured_heats f v hp hr.fixed hb hr.start (hr.duration.le.trans (min_le_left _ _)),
      heat_inverse _ hp.ne']
  have h0 : Tendsto (decoderMap p) (𝓝 u) (𝓝 (physicalChannels (report r f c v T a b))) :=
    he ▸ hc.tendsto u
  obtain ⟨ε,hε,hd⟩ := Metric.eventually_nhds_iff.mp
    (h0.eventually (physical_interior f v hr hb))
  refine ⟨ε/2,half_pos hε,fun s hs => ?_⟩
  have hk : dist s u ≤ ε/2 := (dist_pi_le_iff (half_pos hε).le).mpr fun i => by
    rw [Real.dist_eq]
    exact hs i
  obtain ⟨q,g,hq,hg⟩ := hd (hk.trans_lt (half_lt_self hε))
  exact ⟨q,g,hq,(measured_heats g v hp hq.admissible.fixed hb hr.start
    (hq.admissible.duration.le.trans (min_le_left _ _))).trans
      ((congrArg (forwardHeat p) hg).trans (heat_right_inverse s hp))⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.heat_right_inverse
#print axioms Kasumi.Impact.Atlas.Cylinder.target_add
#print axioms Kasumi.Impact.Atlas.Cylinder.target_sub
#print axioms Kasumi.Impact.Atlas.Cylinder.sign_size
#print axioms Kasumi.Impact.Atlas.Cylinder.worst_exact
#print axioms Kasumi.Impact.Atlas.Cylinder.exposure
