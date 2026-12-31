import ImpactRailEntropyFlux
import ImpactRailMach

/-! The Mach construction uses a single caloric law on the two material
sides. Each stream therefore sees perfect thermal contact before and
after the front. This does not require the two streams to be isothermal. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled
open Crossing (Profile Params)

variable (r : Rig) (f : Profile) (i j : Bool) (x : X)

theorem free_entropy (hy : x 2 = 0) :
    Interface.entropyFlux ((layers r false j).phase i) x transverse -
      Interface.entropyFlux ((air r j f).phase i) x transverse = 0 := by
  have hq : ((layers r false j).phase i).q x 1 = 0 :=
    dry r.d (phase r false j) (speed r j) (stretchJ r j) i x hy
  have hg : ((air r j f).phase i).q x 1 = 0 := rfl
  rw [Interface.entropyFlux,Interface.entropyFlux,component,component,hq,hg,zero_div,zero_div,
    sub_self]

theorem slip_face_entropy (y : Vec) :
    let e := slipFace r j y
    Interface.entropyFlux (e.r.phase i) (point e) transverse -
      Interface.entropyFlux (e.l.phase i) (point e) transverse =
      slipEntropy r i j (face (plane 1) y) := rfl

def PerfectSlip : Prop :=
  ∀ i j x, x 2 = 1 →
    let L := (layers r false j).phase i
    let R := (layers r true j).phase i
    R.θ x = L.θ x ∧ 0 < L.q x 1 ∧
    slipEntropy r i j x = frictionHeat r j / L.θ x ∧ 0 < slipEntropy r i j x

theorem perfect_slip_iff : PerfectSlip r ↔ r.material true = r.material false := by
  constructor
  · intro h
    let z : X := ![0,0,1,0]
    have ht := (h false true z rfl).1
    apply ((r.fits true).two_temperatures (r.fits false)).mp
    exact mul_right_cancel₀ (factor_pos false z one_lt_two).ne' ht
  intro he i j y hy
  have hp : phase r true j = phase r false j := by simp only [phase,he]
  exact ⟨congrArg (fun a => temperature a * factor i y) hp,slip_left_pos r i j y hy,
    slip_entropy_equal r i j y hy (congrArg temperature hp)⟩

variable (d : Drive) (g : StiffPhase.EOS) {ρ γ M N : ℝ}

theorem build_perfect_slip (p : Params) (D : ℝ) (hρ : 0 < ρ) :
    PerfectSlip (build d p D g hρ) :=
  (perfect_slip_iff _).mpr rfl

theorem build_slip_entropy (p : Params) (D : ℝ) (hρ : 0 < ρ) (hy : x 2 = 1) :
    0 < slipEntropy (build d p D g hρ) i j x :=
  (build_perfect_slip d g p D hρ i j x hy).2.2.2

theorem all_mach_entropy (hρ : 0 < ρ) (hγ : 1 < γ) (hM : 0 ≤ M) (hN : 1 < N)
    (ω : ℝ) (S : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    let R := build d ⟨γ,N,hγ,hN⟩ (M-N) g hρ
    ∃ f : Profile, Good R f M N ω ∧ PerfectSlip R ∧
      (∀ y ∈ S, f.u y = 1) ∧ ∀ y, |f.u y - 1| < ε := by
  obtain ⟨v,hv,hs,he⟩ := all_mach d g hρ hγ hM hN ω S hε
  exact ⟨v,hv,build_perfect_slip d g _ _ hρ,hs,he⟩

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.free_entropy
#print axioms Kasumi.Impact.Atlas.Rail.slip_face_entropy
#print axioms Kasumi.Impact.Atlas.Rail.perfect_slip_iff
#print axioms Kasumi.Impact.Atlas.Rail.build_perfect_slip
#print axioms Kasumi.Impact.Atlas.Rail.build_slip_entropy
#print axioms Kasumi.Impact.Atlas.Rail.all_mach_entropy
