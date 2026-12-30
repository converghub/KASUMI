import ImpactReinforcedExperiment

/-! Every member in the calibrated family solves the same coupled
experiment. Heat production, entropy fluxes, capillary conservation
and the mixed stability bound hold on the full open time window. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig)
open Crossing (Profile)
open Control

structure Realized (r : Rig) (f : Profile) (c : Rim.Arc) (w : ℝ) (S : Material) : Prop where
  smooth : Flow.SmoothFlux (experiment r f c S)
  measurable : Flow.MeasurableHeat (experiment r f c S) (Rim.loads r f c)
  coupled : Flow.CoupledLaw (experiment r f c S) (Rim.loads r f c) (Rim.domain r c)
  distribution : Flow.Distribution (experiment r f c S) (Rim.loads r f c) (Rim.domain r c)
  capillary : Surface.Conserves (experiment r f c S) (Rim.membranes c) (Rim.domain r c)
  stable : Robust f c r w S
  margin : 0 < mixedMargin r
  entropy : Rail.criticalSlip r ≤ r.d.V →
    ∀ i φ, Test φ → 0 ≤ φ → tsupport φ ⊆ Rim.domain r c →
    (∫ x, Wedge.work φ (readout (experiment r f c S) (Rim.entropyCurrent r c i)) x) ≤ 0
  strict : Rail.criticalSlip r ≤ r.d.V → ∀ i, 0 <
    net (experiment r f c S) (Rim.entropyCurrent r c i)
      (slab 0 (window r) (Rim.chamber r c (window r))) (fun _ => 1)
  budget : ∀ ws a b, Rim.Sample r c ws a b →
    let m := ledger (experiment r f c S) (Rim.loads r f c) ws a b
    Balance.Closed m ∧ 0 < m.front ∧ 0 < m.drag ∧ 0 < m.fluid ∧ 0 < m.solid ∧ 0 < m.slip

variable {r : Rig} {w : ℝ} {S : Material}

theorem realized (h : Twin r w S) (f : Profile) (c : Rim.Arc) : Realized r f c w S := by
  have hp := twin_rim h f c
  have hj := rim_loads r f c S
  refine ⟨smooth_mesh hp (Rim.smooth _ _ _),measurable hp hj (Rim.measurable _ _ _),
    coupled hp hj (Rim.law _ _ _),(distribution_iff hp hj).mpr (Rim.distribution _ _ _),
    ?_,robust f c h,mixed_margin_pos r,?_,?_,?_⟩
  · intro φ hφ hs
    simp only [experiment,summed hp]
    exact Rim.conserved r f c φ hφ hs
  · intro hc i φ hφ hn hs
    rw [experiment,readout_eq (C := Rim.entropyCurrent r c i) hp (fun _ _ => rfl)]
    exact Rim.second_law r f c hc i φ hφ hn hs
  · intro hc i
    rw [experiment,net_eq (C := Rim.entropyCurrent r c i) hp (fun _ _ => rfl)]
    exact Rim.entropy_sample f i hc rim_window
  intro ws a b h₀
  simp only [experiment,ledger_eq hp hj]
  exact (Rim.balance (f := f) h₀).2.2

def rigOf (d : Rail.Drive) (g : StiffPhase.EOS) {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 1 < γ)
    (M N : ℝ) (hN : 1 < N) :=
  Rail.build d ⟨γ,N,hγ,hN⟩ (M-N) g hρ

variable (d : Rail.Drive) (g : StiffPhase.EOS) {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 1 < γ)

def anchor := rigOf d g hρ hγ 0 2 (by norm_num)

theorem arbitrary_mach {M N : ℝ} (hM : 0 ≤ M) (hN : 1 < N)
    (h : Twin (anchor d g hρ hγ) w S) (ω : ℝ) (U : Finset ℝ)
    {η : ℝ} (hη : 0 < η) :
    let q := rigOf d g hρ hγ M N hN
    Family (anchor d g hρ hγ) q ∧ Rail.criticalSlip q ≤ q.d.V ∧
    ∃ f : Profile, (∀ x : X, x 2 = -1/2 → Rail.Observable q f x M N ω) ∧
      (∀ y ∈ U, f.u y = 1) ∧ (∀ y, |f.u y - 1| < η) ∧
      ∀ c : Rim.Arc, Realized q f c w S ∧ readings q f c S = observedData q f c := by
  intro q
  have hq : Family (anchor d g hρ hγ) q := ⟨rfl,rfl⟩
  obtain ⟨v,hv,hs,he⟩ := Rail.all_mach d g hρ hγ hM hN ω U hη
  have ht := same_family h hq
  refine ⟨hq,?_,v,hv.1,hs,he,fun c => ⟨realized ht v c,all_readings ht v c⟩⟩
  apply le_trans _ q.d.slip.le
  exact (Rail.critical_slip_nonpos q).mpr le_rfl

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.realized
#print axioms Kasumi.Impact.Atlas.Reinforced.arbitrary_mach
