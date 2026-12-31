import ImpactReinforcedRange

/-! The contrast between first jets and a directional modulus. A
single infinitesimal shear modulus identifies the unbounded parameter
exactly. Finite strains identify it inside a material-dependent
neighborhood, with an explicit conditioning factor. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig tilt stretchJ angle)
open Crossing (Profile)
open CrystalStability

def gain (t : ℝ) := t + t^3

def probe (S : Material) (F : Mat) (t : ℝ) := S.P (testShear F t) 1 0

theorem shear_contract (P : Mat) : contract P (outer polarization direction) = P 1 0 := by
  simp [contract,outer,polarization,direction,Fin.sum_univ_three]

theorem probe_derivative (S : Material) (F : Mat) (t : ℝ) :
    HasDerivAt (fun z => S.W (testShear F z)) (probe S F t) t := by
  have h := Rail.line_deriv S.potential F polarization direction t
  rw [shear_contract] at h
  exact h

theorem probe_stiffness {B : Body} {S : Material} (hW : B.W = S.W) (x : X) :
    stiffness B x = deriv (probe S (B.F x)) 0 := by
  have h : deriv (fun z => B.W (testShear (B.F x) z)) = probe S (B.F x) := by
    funext t
    rw [hW]
    exact (probe_derivative _ _ _).deriv
  rw [stiffness,h]

theorem gain_pos {t : ℝ} (ht : 0 < t) : 0 < gain t := by unfold gain; positivity

theorem gain_slope : HasDerivAt gain 1 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  apply (h.add (h.pow 3)).congr_deriv
  norm_num

theorem probe_law (r : Rig) (w J G t : ℝ) :
    probe (material r w) (tilt J G) t = 2*w*r.d.k * gain t := by
  have h := hasDerivAt_id' t
  have hd : HasDerivAt (fun z : ℝ => 2*w*r.d.k*(z^2/2 + z^4/4))
      (2*w*r.d.k * gain t) t := by
    apply ((((h.pow 2).div_const 2).add ((h.pow 4).div_const 4)).const_mul (2*w*r.d.k)).congr_deriv
    unfold gain
    norm_num
  have hw : (fun z => (material r w).W (testShear (tilt J G) z)) =
      (fun z : ℝ => 2*w*r.d.k*(z^2/2 + z^4/4) + (material r w).W (tilt J G)) := by
    funext z
    exact sub_eq_iff_eq_add.mp (shear_energy _ _ _ _ _)
  have hw' := probe_derivative (material r w) (tilt J G) t
  rw [hw] at hw'
  exact hw'.unique (hd.add_const _)

variable {r : Rig} {w : ℝ} {S : Material} {x : X}

theorem probe_germ (h : Twin r w S) (hx : x ∈ Rail.domain r.d)
    (hy : 1 ≤ x 2) (j : Bool) :
    probe S (tilt (stretchJ r j) (angle r.d x)) =ᶠ[𝓝 0] fun t => 2*w*r.d.k * gain t := by
  have hp := piola_germ h.physical.smooth (material_smooth r w) (tilt_germ h hx hy j)
  filter_upwards [hp.comp_tendsto (line_near _ polarization direction)] with t ht
  rw [←probe_law r w (stretchJ r j) (angle r.d x) t]
  exact congrArg (fun P : Mat => P 1 0) ht

theorem tangent_reading (h : Twin r w S) (hx : x ∈ Rail.domain r.d)
    (hy : 1 ≤ x 2) (j : Bool) :
    HasDerivAt (probe S (tilt (stretchJ r j) (angle r.d x))) (2*w*r.d.k) 0 := by
  apply HasDerivAt.congr_of_eventuallyEq _ (probe_germ h hx hy j)
  exact (gain_slope.const_mul _).congr_deriv (mul_one _)

theorem local_calibration (h : Twin r w S) (hx : x ∈ Rail.domain r.d)
    (hy : 1 ≤ x 2) (j : Bool) :
    ∃ η > 0, ∀ t, 0 < t → t < η →
      probe S (tilt (stretchJ r j) (angle r.d x)) t / gain t = 2*w*r.d.k := by
  obtain ⟨η,hη,he⟩ := Metric.eventually_nhds_iff.mp (probe_germ h hx hy j)
  refine ⟨η,hη,fun t ht ht' => ?_⟩
  have hh : dist t 0 < η := by rwa [Real.dist_eq,sub_zero,abs_of_pos ht]
  exact (div_eq_iff (gain_pos ht).ne').mpr (he hh)

theorem probe_stiffness_actual (h : Twin r w S) (f : Profile) (c : Rim.Arc)
    (hx : x ∈ Rim.domain r c) (hy : 1 < x 2) (i : Bool) :
    let B := (select (experiment r f c S) x).phase i
    deriv (probe S (B.F x)) 0 = response r f c S x i := by
  rw [response_eq h f c hx hy]
  rw [experiment_select f c r S x hy]
  exact (tangent_reading h hx.1 hy.le _).deriv

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.shear_contract
#print axioms Kasumi.Impact.Atlas.Reinforced.probe_derivative
#print axioms Kasumi.Impact.Atlas.Reinforced.probe_stiffness
#print axioms Kasumi.Impact.Atlas.Reinforced.gain_pos
#print axioms Kasumi.Impact.Atlas.Reinforced.gain_slope
#print axioms Kasumi.Impact.Atlas.Reinforced.probe_law
#print axioms Kasumi.Impact.Atlas.Reinforced.probe_germ
#print axioms Kasumi.Impact.Atlas.Reinforced.tangent_reading
#print axioms Kasumi.Impact.Atlas.Reinforced.local_calibration
#print axioms Kasumi.Impact.Atlas.Reinforced.probe_stiffness_actual
