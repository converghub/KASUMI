import ImpactRimEntropyThreshold

/-! Second laws for the full cylindrical mesh. The same nonnegative
test sees the capillary impulse, all five heat sources, both entropy
fluxes and their sum. The Mach construction has perfect thermal contact. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

open Control

variable (r : Rig) (f : Profile) (c : Arc)

theorem entropy_detects (hc : Rail.criticalSlip r ≤ r.d.V)
    {T : ℝ} (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) :
    ∃ φ, Test φ ∧ 0 ≤ φ ∧ tsupport φ ⊆ span r c T ∧
      φ (crossing r c (T/2) 0) = 1 ∧ φ (Rail.junction r (T/2) 0) = 1 ∧
      0 < Surface.pairing (sheet c) (Surface.momentumFlow (energy c) 1) φ ∧
      reading r f c φ - work r f c φ = ∑ l, heats r f c φ l ∧
      (∀ l, 0 < heats r f c φ l) ∧
      (∀ i, (∫ x, Wedge.work φ (entropyFlux r f c i) x) < 0) ∧
      (∫ x, Wedge.work φ (mixtureFlux r f c) x) < 0 := by
  obtain ⟨φ,hp,hn,hs,ha,hj,hq,_,_,_,he,hl⟩ := detects r f c hT ht
  have hk := hs.trans (sample (c := c) hT ht).inside
  have hu (i : Bool) := entropy_strict r f c i hc hp hn hk (T/2) 0
    (by rw [hj]; exact one_pos)
  refine ⟨φ,hp,hn,hs,ha,hj,hq,he,hl,hu,?_⟩
  rw [mixture_reading r f c hp hk]
  exact add_neg (hu false) (hu true)

theorem entropy_criteria :
    (SecondLaw r f c ↔ Rail.criticalSlip r ≤ r.d.V) ∧
    (MixtureLaw r f c ↔ mixtureCriticalSlip r ≤ r.d.V) ∧
    (SecondLaw r f c → MixtureLaw r f c) :=
  ⟨second_law_iff r f c,mixture_law_iff r f c,mixture_of_streams r f c⟩

theorem entropy_conservation (hc : Rail.criticalSlip r ≤ r.d.V) :
    Flow.CoupledLaw (mesh r f c) (loads r f c) (domain r c) ∧
    Flow.Distribution (mesh r f c) (loads r f c) (domain r c) ∧
    Surface.Conserves (mesh r f c) (membranes c) (domain r c) ∧
    SecondLaw r f c ∧ MixtureLaw r f c ∧
    (∀ i, 0 < net (mesh r f c) (entropyCurrent r c i)
      (slab 0 (Rail.horizon r) (chamber r c (Rail.horizon r))) (fun _ => 1)) := by
  have h := second_law r f c hc
  exact ⟨law _ _ _,distribution _ _ _,conserved _ _ _,h,mixture_of_streams _ _ _ h,
    fun i => entropy_sample f i hc complete_sample⟩

variable (d : Rail.Drive) (g : StiffPhase.EOS) {ρ γ M N : ℝ}

theorem build_entropy (p : Crossing.Params) (D : ℝ) (hρ : 0 < ρ) :
    let R := Rail.build d p D g hρ
    Rail.PerfectSlip R ∧ SecondLaw R f c ∧ MixtureLaw R f c ∧
    (∀ i j y, jump (entropyCurrent R c i) (slipFace R j y) =
      Rail.frictionHeat R j / ((layers R false j).phase i).θ (face (plane 1) y) ∧
      0 < jump (entropyCurrent R c i) (slipFace R j y)) := by
  intro R
  have h := Rail.build_perfect_slip d g p D hρ
  have hi := perfect_second_law R f c h
  refine ⟨h,hi,mixture_of_streams R f c hi,?_⟩
  intro i j y
  rw [slip_entropy]
  exact (h i j _ (Rail.plane_height y 1)).2.2

theorem all_mach_entropy (hρ : 0 < ρ) (hγ : 1 < γ) (hM : 0 ≤ M) (hN : 1 < N)
    (ω : ℝ) (S : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    let R := Rail.build d ⟨γ,N,hγ,hN⟩ (M-N) g hρ
    ∃ v : Profile, (∀ z : X, z 2 = -1/2 → Rail.Observable R v z M N ω) ∧
      Flow.Distribution (mesh R v c) (loads R v c) (domain R c) ∧
      Surface.Conserves (mesh R v c) (membranes c) (domain R c) ∧
      Rail.PerfectSlip R ∧ SecondLaw R v c ∧ MixtureLaw R v c ∧
      (∀ y ∈ S, v.u y = 1) ∧ ∀ y, |v.u y - 1| < ε := by
  intro R
  obtain ⟨v,hv,hp,hs,he⟩ := Rail.all_mach_entropy d g hρ hγ hM hN ω S hε
  have hi := perfect_second_law R v c hp
  exact ⟨v,hv.1,distribution _ _ _,conserved _ _ _,hp,hi,mixture_of_streams R v c hi,hs,he⟩

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.entropy_detects
#print axioms Kasumi.Impact.Atlas.Rim.entropy_criteria
#print axioms Kasumi.Impact.Atlas.Rim.entropy_conservation
#print axioms Kasumi.Impact.Atlas.Rim.build_entropy
#print axioms Kasumi.Impact.Atlas.Rim.all_mach_entropy
