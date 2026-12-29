import ImpactWindowPath
import ImpactWindowEntropy
import ImpactWindowSelected
import ImpactReinforcedSample

/-! A single statement for the constructed coupled distribution, both entropy inequalities, caloric traces and the complete mixed margin on the viscosity window. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

variable {r : Rig} {k₀ : ℝ} {S : Material}
variable (f : Profile) (c : Rim.Arc)

open Control

def StableSelection (r : Rig) (f : Profile) (c : Rim.Arc) (S : Material) (k₀ : ℝ)
    (v : Models r) : Prop :=
  ∀ x ∈ Rim.domain r c, ∀ i,
    let m := select (experiment r f c S) x
    let B := m.phase i
    let s := Rim.specificEntropy r c i m x
    LocalAgreement v c i m x ∧ Verified v c i m x ∧
    (B.solid = true → B.W = S.W ∧ B.P = S.P ∧ B.ρ x * jac (B.F x) = r.o.ρ ∧
      ∃ hh : 0 < Rim.thermalLabel i m x,
        let u := actualLaw v c i m x hh
        Reinforced.Elliptic B x r.o.ρ u s (mixedMargin r) ∧
        Reinforced.secondVariation B x r.o.ρ u s Reinforced.polarization
          Reinforced.direction 0 = 2*k₀*r.d.k)

def WindowLaw (r : Rig) (S : Material) (v : Models r) : Prop :=
  0 < mixedMargin r ∧
  ∀ x : X, ∀ hx : x ∈ domain r.d, 1 ≤ x 2 → ∀ j i a b z,
    let η := rankTest r S v j i x hx.2.2 a b z
    mixedMargin r * (dot a a * dot b b + z^2) ≤ η ∧
      ((a ≠ 0 ∧ b ≠ 0) ∨ z ≠ 0 → 0 < η)

def Valid (r : Rig) (f : Profile) (c : Rim.Arc) (S : Material) (k₀ : ℝ) (v : Models r) : Prop :=
  let m := experiment r f c S
  let J := curved r f c (Stability.heat v)
  let A := Rim.domain r c
  MaterialConditions r k₀ S ∧
  Flow.CoupledLaw m J A ∧ Flow.Distribution m J A ∧
  Surface.Conserves m (Rim.membranes c) A ∧
  OnEdges (Surface.Attached J (Rim.membranes c)) m A ∧
  Streams r f c S ∧ Mixture r f c S ∧
  StableSelection r f c S k₀ v ∧ WindowLaw r S v ∧
  (∀ x : X, ∀ hy : x 2 < 2, ∀ i,
    Interface.SolidFront (twinBody r S false i) (twinBody r S true i) x axis r.D
      (lawFor v (factor_pos i x hy)) (entropy (phase r true false) (factor i x))
      (entropy (phase r true true) (factor i x))) ∧
  (∀ φ, Test φ → Function.support φ ⊆ A →
    Flow.observed m φ - Flow.work m J φ = ∑ i, Flow.heats m J φ i) ∧
  ∀ ws a b, Rim.Sample r c ws a b →
    let E := slab a b ws
    let l := report r f c S ws a b (Stability.heat v)
    (∀ i k, net m (Flow.flux i k) E (fun _ => 1) =
      account (Flow.source i k) (Flow.rhs J i k) m (Control.unit E)) ∧
    (∀ i, 0 < net m (Rim.entropyCurrent r c i) E (fun _ => 1)) ∧
    Balance.Closed l ∧ 0 < l.front ∧ 0 < l.drag ∧ 0 < l.fluid ∧ 0 < l.solid ∧ 0 < l.slip

theorem valid (h : MaterialConditions r k₀ S) (ht : criticalSlip r ≤ r.d.V) (v : Models r) :
    Valid r f c S k₀ v := by
  have hs := (second_law f c h).mpr ht
  have hc := capillary f c h v
  refine ⟨h,coupled f c h v (Subset.refl _),distribution f c h v (Subset.refl _),
    hc.1,hc.2,hs,mixture_of_streams f c h hs,?_,?_,solid h v,fun _ => five f c h v,?_⟩
  · intro x hx i
    have H := selected_local f c hx i S v
    exact ⟨H.1,H.2,selected f c hx i h v⟩
  · exact ⟨Reinforced.mixed_margin_pos r,fun _ hx hy j i a b z =>
      ⟨mixed h hx hy v j i a b z,positive h hx hy v j i a b z⟩⟩
  intro ws a b s
  have H := balance f c h v s
  exact ⟨H.2.1,fun i => (outflow f c h hs i s).1,H.2.2⟩

theorem exact_split (h : MaterialConditions r k₀ S) (ht : criticalSlip r ≤ r.d.V) (q : ℝ) :
    (∃ v : Models r, Stability.heat v = q ∧ inspect S v = common r S ∧
      ∀ p d, Valid r p d S k₀ v) ↔ q ∈ Ioo 0 (cap r) := by
  refine ⟨fun ⟨v,hv,_⟩ => hv ▸ heat_mem v,fun hq => ?_⟩
  obtain ⟨v,he⟩ := (exact_choice (positive_solid r) q).mpr hq
  exact ⟨v,he,identical h v,fun p d => valid p d h ht v⟩

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.valid
#print axioms Kasumi.Impact.Atlas.Rail.Window.exact_split
