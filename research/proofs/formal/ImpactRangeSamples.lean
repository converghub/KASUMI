import ImpactRangeMach

/-! A field witness, all sample constraints, and subarc mechanics on every shorter time interval. The pressure shift can increase while the other three thermodynamic constants remain prescribed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Realization
open Coupled MeasureTheory Set Filter
open scoped Topology

open Cylinder
open Crossing (Profile Params)
open Rail (Rig Drive)
open Rim (Arc)

variable {f g : Profile} {S : Set ℝ} {μ : Measure ℝ} {h : ℝ}

variable {r q : Rig} {c : Arc} {T a b M N ω ρ : ℝ} {v : Vec} {x : Channels}

variable (p : Params) (G : StiffPhase.EOS) {d : Drive} {ξ : ℝ}


structure Tunable (p : Params) (G : StiffPhase.EOS) (r : Rig) : Prop where
  gas : r.p = p
  common : r.material false = r.material true
  exponent : (r.material true).g.γ = G.γ
  offset : G.pInf ≤ (r.material true).g.pInf
  heatCapacity : (r.material true).g.cv = G.cv
  energyOrigin : (r.material true).g.q = G.q

structure Experiment (p : Params) (G : StiffPhase.EOS) (c : Arc) (v : Vec)
    (M ω T a b : ℝ) (S : Set ℝ) (f : Profile) (ξ : ℝ) (x : Channels)
    (r : Rig) (g : Profile) : Prop where
  materialLaw : Tunable p G r
  exchange : r.d.ξ = ξ
  sample : Preserves S f g
  field : Realized r g c T a b x
  measured : ∀ i t z, readings r g c v i t z M p.M ω
  detection : ∀ t ∈ Ioc (0:ℝ) T,
    ((∃ z φ, |z| < c.R/2 ∧ Detection r g c v t z φ) ↔ active v) ∧
    ((∃ u w, Band c u w ∧ flux r g c v t u w .energy ≠ 0) ↔ active v)

theorem prepare (hM : 0 ≤ M) (hc : Calibration p f v M ω)
    (ha : anchor ∈ S) {w : ℝ}
    (hs : Separated p (raise G a b (demand x)) c T a b S f x ξ w) :
    ∃ r g, Experiment p G c v M ω T a b S f ξ x r g ∧ exposure T a b*material r = w := by
  obtain ⟨ρ,hρ,d,g,hd,hg,hr,hw⟩ := hs
  let R := setup p (raise G a b (demand x)) hρ d
  have hi : Tunable p G R :=
    ⟨rfl,rfl,rfl,le_add_of_nonneg_right (show 0 ≤ reserve G a b (demand x) from le_max_left _ _),
      rfl,rfl⟩
  refine ⟨R,g,⟨hi,hd,hg,hr,law (r:=R) hM (still p hg ha hc) rfl c,fun t ht => ?_⟩,hw⟩
  have he : t ≤ R.d.ν/R.d.k := ht.2.trans (hr.valid.trans (min_le_left _ _))
  exact ⟨detection_iff R g c v ht.1 he
    (((Rail.critical_slip_nonpos R).mpr le_rfl).trans d.slip.le),active_flux R g c v ht.1 he⟩

theorem necessary {w : ℝ} (hr : Realized r g c T a b x)
    (hw : exposure T a b * material r = w) : w ∈ Ioo 0 (x 0) ∧ Tail x := by
  have hp := exposure_pos hr.time hr.range.ordered
  have he := (channels g c 0 hr.fixed hr.time hr.range.ordered).mp (hr.heat 0)
  rw [factorization g 0 c hr.fixed hr.time hr.range.ordered] at he
  have hu := monotone_value r hr.time hr.range.ordered (air_pos g c)
  rw [value,mul_zero,zero_add] at hu
  rw [←hw]
  exact ⟨⟨mul_pos hp (material_pos r),hu.trans_eq he.1⟩,(admissible hr).2⟩

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.prepare
#print axioms Kasumi.Impact.Atlas.Realization.necessary
