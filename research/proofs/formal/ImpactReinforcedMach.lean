import ImpactReinforcedProbe
import ImpactReinforcedEntropy

/-! The attainable wave and curl do not require shortening the time
window to achieve rank-one stability. The whole admissible ray of
weights is available on the same measured fields. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig)
open Crossing (Profile)
open Control

variable (r : Rig) (f : Profile) (c : Rim.Arc) (w : ℝ)

structure Loaded : Prop where
  system : Flow.CoupledLaw (rim r f c w) (Rim.loads r f c) (Rim.domain r c)
  weak : Flow.Distribution (rim r f c w) (Rim.loads r f c) (Rim.domain r c)
  conserved : Surface.Conserves (rim r f c w) (Rim.membranes c) (Rim.domain r c)
  streams : SecondLaw r f c w
  total : MixtureLaw r f c w
  stable : Stable r w (rim r f c w) (Rim.domain r c)
  margin : 0 < mixedMargin r
  entropy : ∀ i, 0 < net (rim r f c w) (Rim.entropyCurrent r c i)
    (slab 0 (window r) (Rim.chamber r c (window r))) (fun _ => 1)
  caloric : let d := ledger (rim r f c w) (Rim.loads r f c)
             (Rim.chamber r c (window r)) 0 (window r)
            Balance.Closed d ∧ 0 < d.front ∧ 0 < d.drag ∧ 0 < d.fluid ∧ 0 < d.solid ∧ 0 < d.slip
  transverse : ∀ x : X, 1 < x 2 → ∀ i,
    stiffness ((select (rim r f c w) x).phase i) x = 2*w*r.d.k

theorem loaded (hc : Rail.criticalSlip r ≤ r.d.V) (hw : weight r ≤ w) :
    Loaded r f c w := by
  have hs := (Rim.second_law_iff r f c).mpr hc
  have hm := (Rim.mixture_law_iff r f c).mp (Rim.mixture_of_streams r f c hs)
  refine ⟨rim_law _ _ _ _,rim_distribution _ _ _ _,rim_conserved _ _ _ _,
    (second_law_iff _ _ _ _).mpr hc,(mixture_law_iff _ _ _ _).mpr hm,
    rim_stable r f c w hw,mixed_margin_pos _,entropy_window r f c w hc,
    (rim_balance (f := f) (w := w) rim_window).2.2.2,?_⟩
  intro x hx i
  rw [rim_select r f c w x hx,stiffness_actual]

theorem all_mach (d : Rail.Drive) (g : StiffPhase.EOS) {ρ γ M N : ℝ} (hρ : 0 < ρ)
    (hγ : 1 < γ) (hM : 0 ≤ M) (hN : 1 < N) (ω : ℝ) (S : Finset ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    let R := Rail.build d ⟨γ,N,hγ,hN⟩ (M-N) g hρ
    ∃ v : Profile, (∀ z : X, z 2 = -1/2 → Rail.Observable R v z M N ω) ∧
      (∀ y ∈ S, v.u y = 1) ∧ (∀ y, |v.u y - 1| < ε) ∧
      0 < window R ∧ 0 < weight R ∧
      ∀ C : Rim.Arc, ∀ W ≥ weight R, Loaded R v C W := by
  intro R
  obtain ⟨v,hv,hp,hs,he⟩ := Rail.all_mach_entropy d g hρ hγ hM hN ω S hε
  have hc : Rail.criticalSlip R ≤ R.d.V := by
    apply le_trans _ R.d.slip.le
    rw [Rail.critical_slip_nonpos,(Rail.perfect_slip_iff R).mp hp]
  exact ⟨v,hv.1,hs,he,window_pos _,weight_pos _,fun C W hW => loaded R v C W hc hW⟩

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.loaded
#print axioms Kasumi.Impact.Atlas.Reinforced.all_mach
