import ImpactRimEntropyConverse

/-! A probe covering a neighbourhood of a junction sees strictly
positive bulk and surface entropy separately. The criterion includes
Borel control volumes as well as smooth probes. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

open scoped Topology
variable (r : Rig) (f : Profile) (c : Arc) (i : Bool) {φ : Scalar}

theorem volume_entropy_able (hp : Nice φ) (hk : HasCompactSupport φ)
    (hs : Function.support φ ⊆ domain r c) :
    Integrable (fun z => bulk (mesh r f c) (volumeEntropy i) z * φ z) volume := by
  refine (volume_able (select_nice (density_nice (entropy_smooth i r f c))) hp hk).congr
    (Eventually.of_forall fun z => ?_)
  change density (continuedCurrent r c i) (select (mesh r f c) z) z * φ z =
    volumeEntropy i (select (mesh r f c) z) z * φ z
  by_cases hz : φ z = 0
  · rw [hz,mul_zero,mul_zero]
  have hy := (hs hz).1.2.2
  rw [continued_density r c i _ z hy]
  exact congrArg (· * φ z) (every_select (entropy_density r f c i z hy) z)

theorem entropy_volume_pos (h : Rail.Sees r φ) (hs : Function.support φ ⊆ domain r c) :
    0 < Flow.component (mesh r f c) (volumeEntropy i) φ := by
  have hn (z : X) : 0 ≤ bulk (mesh r f c) (volumeEntropy i) z * φ z := by
    by_cases hz : φ z = 0
    · simp [hz]
    exact mul_nonneg (entropy_bulk r f c i z (hs hz)).1 (h.nonneg z)
  have hi := volume_entropy_able r f c i h.bounded h.compact hs
  apply (integral_pos_iff_support_of_nonneg hn hi).mpr
  obtain ⟨y,hy⟩ := Rail.along_layer h true
  apply Measure.measure_pos_of_mem_nhds volume (x := y)
  filter_upwards [hy] with z hz
  exact (mul_pos ((entropy_bulk r f c i z (hs hz.1.ne')).2.mpr hz.2.1) hz.1).ne'

theorem entropy_front_pos (h : Rail.Sees r φ) :
    0 < area (shock r.D) (jump (entropyCurrent r c i) ∘ longitudinalFace r f c) φ := by
  have he (y : Vec) : jump (continuedCurrent r c i) (longitudinalFace r f c y) *
      φ (face (shock r.D) y) =
      jump (entropyCurrent r c i) (longitudinalFace r f c y) * φ (face (shock r.D) y) := by
    by_cases hy : φ (face (shock r.D) y) = 0
    · rw [hy,mul_zero,mul_zero]
    rw [continued_jump r c i (longitudinalFace r f c y) (h.physical hy).2.2.le]
  have hn (y : Vec) : 0 ≤ jump (entropyCurrent r c i) (longitudinalFace r f c y) *
      φ (face (shock r.D) y) := by
    by_cases hy : φ (face (shock r.D) y) = 0
    · simp [hy]
    exact mul_nonneg (front_entropy r f c i y (h.physical hy).2.2).le (h.nonneg _)
  have hj : Nice (jump (continuedCurrent r c i) ∘ longitudinalFace r f c) :=
    (jump_nice (entropy_smooth i r f c)).2.2
  have hi := area_able (shock r.D) hj h.bounded h.compact
  apply (integral_pos_iff_support_of_nonneg hn (hi.congr (Eventually.of_forall he))).mpr
  obtain ⟨y,hy⟩ := Rail.along_shock h
  apply Measure.measure_pos_of_mem_nhds volume (x := y)
  filter_upwards [hy] with z hz
  exact (mul_pos (front_entropy r f c i z (h.physical hz.ne').2.2) hz).ne'

theorem entropy_surface_pos (hc : Rail.criticalSlip r ≤ r.d.V) (h : Rail.Sees r φ)
    (hs : Function.support φ ⊆ domain r c) :
    0 < surface (mesh r f c) (jump (entropyCurrent r c i)) φ := by
  have hj := entropy_edges r f c i hc
  rw [mesh,surface_split]
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (surface_pos hj.1 (inside hs) (indicator_nonneg (fun z _ => h.nonneg z)))
      (surface_pos hj.2.1 (inside hs) (indicator_nonneg (fun z _ => h.nonneg z))))
    (entropy_front_pos r f c i h)

theorem entropy_strict (hc : Rail.criticalSlip r ≤ r.d.V) (hp : Test φ) (hn : 0 ≤ φ)
    (hs : tsupport φ ⊆ domain r c) (t z : ℝ) (ht : 0 < φ (Rail.junction r t z)) :
    (∫ x, Wedge.work φ (entropyFlux r f c i) x) < 0 := by
  have hφ := (subset_tsupport φ).trans hs
  have h : Rail.Sees r φ := ⟨nice hp.smooth.continuous,hp.cpt,hφ.trans inter_subset_left,
    hn,t,z,hp.smooth.continuous.continuousAt.eventually (eventually_gt_nhds ht)⟩
  exact (lt_add_of_pos_right _ (add_pos (entropy_volume_pos r f c i h hφ)
    (entropy_surface_pos r f c i hc h hφ))).trans_eq (entropy_balance r f c i hp hs)

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.volume_entropy_able
#print axioms Kasumi.Impact.Atlas.Rim.entropy_volume_pos
#print axioms Kasumi.Impact.Atlas.Rim.entropy_front_pos
#print axioms Kasumi.Impact.Atlas.Rim.entropy_surface_pos
#print axioms Kasumi.Impact.Atlas.Rim.entropy_strict
