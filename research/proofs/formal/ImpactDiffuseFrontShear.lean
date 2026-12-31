import ImpactDiffuseFrontShearPassage
import ImpactDiffuseFrontShearSpecimen
import ImpactDiffuseFrontShearRisk
import ImpactDiffuseFrontShearAttainment
import ImpactDiffuseFrontShearProxy

/-!
A thermally stratified plane shock in one elastic solid. Two independent transverse waves
solve the full balance system and their vorticity can cross the front. The shock-relative
normal Mach number is greater than one. The total upstream laboratory Mach number is
prescribed at the designated crossing time. The smooth material class admits exact thermal
ambiguity. A separate finite calibration by temperatures along the isochore bounds the error
without a reference flow solution.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry

theorem all_mach (w : Medium) (M L : ℝ) (hM : 1 < M) (hL : 0 ≤ L)
    (Ω Γ : ℝ → ℝ) (hΩ : Continuous Ω) (hΓ : Continuous Γ) (b K : ℝ) :
    let D := setup w M L hM
    Common w (energy D) ∧
    ∃! P : Waves, Targets D P Ω Γ b K 0 ∧
      (∀ G, Common w G → Certified D P G) ∧
      (∀ x, relativeMach D P false x = M ∧ relativeMach D P true x < 1) ∧
      (∀ x, OnPlane D x → x 0 = b → laboratory D P x = L) ∧
      (∀ x, OnPlane D x → curl (body D P true) x 1 = D.r*Ω (x 0) ∧
        throughput D P true x = Γ (x 0)) ∧
      (∀ φ, NoAtoms (recorded (experiment D P) φ)) ∧
      ∀ a c, a < c → recorded (experiment D P) (sensor D P a c).φ ≠ 0 := by
  intro D
  obtain ⟨P,hp,hu⟩ := inverse_flux D Ω Γ b K 0 hΩ hΓ
  have hc := (baseline D D rfl P).ordered
  refine ⟨baseline D,P,⟨hp,fun G hg => hg D rfl P,
    fun x => ⟨hc.incident x,hc.transmitted x⟩,fun x hx ht => ?_,
    outgoing_targets D P Ω Γ b K 0 hp,atomless D P,fun _ _ ha => present D P ha⟩,
    fun Q hq => hu _ hq.1⟩
  exact (lab_normal D P x (hp.2 x hx ht).2).trans (calibration w M L hM hL).2

theorem passing_front (w : Medium) (M L : ℝ) (hM : 1 < M) (hL : 0 ≤ L)
    (b Ω ε : ℝ) (ho : Ω ≠ 0) (he : 0 < ε) :
    let D := setup w M L hM
    let P := passing D b Ω ε
    Passage D b Ω ε P ∧ Certified D P (energy D) ∧
    (∀ x, relativeMach D P false x = M ∧ L ≤ laboratory D P x ∧
      laboratory D P x < L + ε/6) ∧
    (∀ x, OnPlane D x → x 0 = b → laboratory D P x = L) ∧
    (∀ y z t, t < b → observedCurl D b Ω ε (station D false (slow D) b y z t) = Ω) ∧
    (∀ y z t, b < t → observedCurl D b Ω ε (station D true (slow D) b y z t) =
      ((3*M-1)/2)*Ω) := by
  intro D P
  have hs := pulse_passage D b Ω ε he ho
  have hc := baseline D D rfl P
  have hl : DiffuseFront.laboratory D = L := (calibration w M L hM hL).2
  refine ⟨hs,hc,fun x => ⟨hc.ordered.incident x,?_⟩,
    fun x hx ht => (hs.center false x hx ht).2.2.2.trans hl,
    before_peak D b Ω ε he,after_peak D b Ω ε he⟩
  rw [←hl]
  exact hs.laboratory_range x

theorem indistinguishable_interval {w : Medium} (T : Campaign w)
    (l r : ℝ) (hl : 1 ≤ l) (hr : l < r) :
    ∃ (a b : ℝ) (G H : Plane → ℝ) (u : ℝ), l < a ∧ a < b ∧ b < r ∧ 0 < u ∧
      CompatibleShift T (Icc a b) G u ∧ CompatibleShift T (Icc a b) H (-u) ∧
      ∀ D : Regime, D.toMedium = w → D.mach ∈ Icc a b →
        DerivativeData D G ∧ DerivativeData D H ∧
        (∀ y z, 3*w.c*u < max |z-frontHeat D G y| |z-frontHeat D H y|) ∧
        ∀ (P : Waves) (c d z : ℝ), c < d →
          3*w.c*u*(d-c) <
            max |z-Calorimetry.shock (experiment D P) G (sensor D P c d).φ|
                |z-Calorimetry.shock (experiment D P) H (sensor D P c d).φ| := by
  obtain ⟨a,b,h₁,h₂,h₃,hk⟩ := continuum T l r hl hr
  obtain ⟨G,H,u,hu,hg,hh⟩ := paired_laws T _ hk
  refine ⟨a,b,G,H,u,h₁,h₂,h₃,hu,hg,hh,fun D hw hm =>
    ⟨(joint_effect hg D hw hm).1,(joint_effect hh D hw hm).1,fun y z => ?_,
    fun P c d z hc => ?_⟩⟩
  · rw [point_risk hg hh hu D hw hm]
    exact (risk_floor D u hu hw).trans_le (le_add_of_nonneg_left (abs_nonneg _))
  rw [band_risk hg hh hu D hw hm P c d z hc]
  exact (mul_lt_mul_of_pos_right (risk_floor D u hu hw) (sub_pos.mpr hc)).trans_le
    (le_add_of_nonneg_left (abs_nonneg _))

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.all_mach
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.passing_front
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.indistinguishable_interval
