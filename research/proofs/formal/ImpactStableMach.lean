import ImpactStablePath

/-! All prescribed incoming laboratory Mach numbers and curls, with a sharp positive radius on every crossing sample. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

open PhaseAffine
open Crossing (Profile)
open Curved (shock)
variable {r : Rig} {hp : 0 < (r.material true).p}
variable (v : Reconstruction (r.material true) hp r.o.rise)
variable (f : Profile)

variable {φ : Scalar}

variable (c : Rim.Arc)
open Control

def Persistent (r : Rig) (f : Profile) (c : Rim.Arc) (w : Models r) : Prop :=
  let A := Rim.domain r c
  let J := curved r f c (heat w)
  Flow.CoupledLaw (Rim.mesh r f c) J A ∧
  Flow.Distribution (Rim.mesh r f c) J A ∧
  (∀ n k, Flow.rhs J n k = Flow.rhs (Rim.loads r f c) n k) ∧
  (∀ i x, x ∈ A → Verified w c i (select (Rim.mesh r f c) x) x) ∧
  (∀ j h, ∀ hh : 0 < h,
    Interface.Germ.Agrees (thermalEOS (phase r true j).g hh) (lawFor w hh)
      (phase r true j).ρ⁻¹ (entropy (phase r true j) h)) ∧
  (∀ j (x : X) (hy : x 2 < 2) i, 0 < x 0 → x 0 < horizon r → 1 ≤ x 2 →
    ∀ a b c', (a ≠ 0 ∧ b ≠ 0) ∨ c' ≠ 0 →
      0 < deriv (deriv (testedLine w j hy i a b c')) 0) ∧
  ∀ ws a b, Rim.Sample r c ws a b →
    let m := arcBook r f c ws a b (heat w)
    Balance.Closed m ∧ 0 < m.front ∧ 0 < m.drag ∧ 0 < m.fluid ∧ 0 < m.solid ∧ 0 < m.slip

theorem persists (w : Models r) : Persistent r f c w := by
  have H := curved_solution w f c (Subset.refl _)
  exact ⟨H,Flow.distributional (Rim.smooth r f c) H,curved_rhs f c r _,
    fun i x hx => caloric w f c i x hx.1.2.2,fun j _ hh => at_phase w j hh,
    fun j _ hy i => strong w j hy i,
    fun _ _ _ h => (arc_balance w f c h).2.2⟩

theorem sharp (r : Rig) {φ : Scalar} (h : Sees r φ) :
    0 < width r φ ∧
    (∀ x, (∃ w : Models r, Persistent r f c w ∧ arcHeats r f c φ (heat w) 0 = x) ↔
      x ∈ Ioo (floor r f φ) (floor r f φ + width r φ)) ∧
    ∀ y ε, (∀ w : Models r, |arcHeats r f c φ (heat w) 0-y| ≤ ε) ↔
      |y-middle r f φ| + width r φ/2 ≤ ε := by
  refine ⟨wide h,fun x => ?_,arc_price f c h⟩
  simp only [persists f c,true_and,arc_eq f c h,attainable f h]

theorem all_mach (d : Drive) (g : StiffPhase.EOS) {ρ γ M N : ℝ}
    (hρ : 0 < ρ) (hγ : 1 < γ) (hM : 0 ≤ M) (hN : 1 < N)
    (ω : ℝ) (S : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    let R := build d ⟨γ,N,hγ,hN⟩ (M-N) g hρ
    ∃ f : Profile, (∀ z : X, z 2 = -1/2 → Observable R f z M N ω) ∧
      Surface.Conserves (Rim.mesh R f c) (Rim.membranes c) (Rim.domain R c) ∧
      PerfectSlip R ∧ Rim.SecondLaw R f c ∧ Rim.MixtureLaw R f c ∧
      (∀ y ∈ S, f.u y = 1) ∧ (∀ y, |f.u y - 1| < ε) ∧
      0 < horizon R ∧ Rim.Sample R c (Rim.chamber R c (horizon R)) 0 (horizon R) ∧
      (∀ w : Models R, Persistent R f c w) ∧
      ∀ φ, Sees R φ →
        0 < width R φ ∧
        (∀ x, (∃ w : Models R, arcHeats R f c φ (heat w) 0 = x) ↔
          x ∈ Ioo (floor R f φ) (floor R f φ + width R φ)) ∧
        ∀ y e, (∀ w : Models R, |arcHeats R f c φ (heat w) 0-y| ≤ e) ↔
          |y-middle R f φ| + width R φ/2 ≤ e := by
  intro R
  obtain ⟨f,hm,_,hs,hp,he,hi,hu,hf⟩ := Rim.all_mach_entropy c d g hρ hγ hM hN ω S hε
  refine ⟨f,hm,hs,hp,he,hi,hu,hf,horizon_pos,Rim.complete_sample,persists f c,?_⟩
  intro φ h
  simpa only [persists f c,true_and] using sharp f c R h

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.persists
#print axioms Kasumi.Impact.Atlas.Rail.Stability.sharp
#print axioms Kasumi.Impact.Atlas.Rail.Stability.all_mach
