import ImpactArcObserverMixed

/-! Observation, identification and sharp uncertainty in the reinforced curved experiment. Laboratory Mach number and the strictly supersonic relative normal Mach number are independent. The thermodynamic class, material conditions and measurement model are fixed throughout. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

open Rail.Window (boundary)
open Reinforced (experiment)
variable (f : Profile) (c : Rim.Arc) (h : MaterialConditions r w S) (v : Models r)

open Rail (Drive build)

def complete :=
  certified f c h v ∧
  (∀ (P : Protocol (scene f c h v)) (e : Stream) (ε : ℝ),
    bounded ε e → scanned f c h v P e ⊆ positive →
    ∃ T ⊆ scanned f c h v P e, ∃ Y ⊆ received f c h v P e,
      ∃ _inst : Fintype T, ∃ _meas : Fintype Y, numerical f c h v P e T Y ε) ∧
  (∀ P : Protocol (scene f c h v), ¬ informative f c h v P →
    points f c h v P ⊆ positive → ∀ V ∈ 𝓝 (hidden r),
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ m : Models r, robust_branch f c h v P V a m) ∧
  ∀ V ∈ 𝓝 (hidden r), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ m : Models r, Sharp v ∅ V a m ∧
    ∀ (T L : ℝ) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) (hL : 0 < L),
      demanding f c h m (meter f c h m hT ht hL) a

theorem observer : complete f c h v :=
  ⟨verify f c h v,fun P e _ => certificate f c h v P e,
    fun P hp hs _ => optimal f c h v P hp hs,fun _ => physical_mixture f c h v⟩

theorem all_speeds (d : Drive) (g : StiffPhase.EOS) {ρ γ M N : ℝ}
    (hρ : 0 < ρ) (hγ : 1 < γ) (hM : 0 ≤ M) (hN : 1 < N)
    (ω : ℝ) (T : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    let r := build d ⟨γ,N,hγ,hN⟩ (M-N) g hρ
    ∃ p : Profile, (∀ y ∈ T, p.u y = 1) ∧ (∀ y, |p.u y - 1| < ε) ∧
      0 < Reinforced.mixedMargin r ∧ 0 < cap r ∧ 0 < d.ν/d.k ∧
      (∃ v : Models r, Rail.Stability.heat v = cap r/2) ∧
      (∀ w ≥ Reinforced.weight r, MaterialConditions r w (Reinforced.material r w)) ∧
      ∀ w S (h : MaterialConditions r w S), Rail.Window.Complete r S w ∧
        ∀ c : Rim.Arc, (∀ y, face (shock r.D) y 2 = -1/2 → ∀ i,
          Rail.Window.Measured r p c S y i M N ω) ∧
          ∀ v : Models r, complete p c h v := by
  intro R
  obtain ⟨p,ho,hp,hm,hq,ht,hv,hw,hs⟩ := all_mach d g hρ hγ hM hN ω T hε
  exact ⟨p,ho,hp,hm,hq,ht,hv,hw,fun k A ha =>
    ⟨(hs k A ha).1,fun a => ⟨((hs k A ha).2 a).1,observer p a ha⟩⟩⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.observer
#print axioms Kasumi.Impact.Atlas.ArcObserver.all_speeds
