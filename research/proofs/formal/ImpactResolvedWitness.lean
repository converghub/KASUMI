import ImpactResolvedPair
import ImpactResolvedControl

/-! Both interpretations of the fluid shock extend to genuine solutions
of the atlas laws. The mesh, all bulk fields, the traces, and every
conservative source measurement are common to the two solutions. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Resolved
open Coupled Flow Control MeasureTheory Set
open StiffPhase (EOS)

def single (B : Body) : State Unit := ⟨fun _ => B,0,0⟩
def sampleMesh : Mesh Unit := .split wall (.leaf (single ahead)) (.leaf (single behind))
def sampleLoads (g : EOS) : Loads Unit := fun _ _ => pairRates g

variable {ρ e θ p u : ℝ} {g : EOS}

theorem single_interior (h : 0 < ρ) (x : X) :
    Flow.Interior (single (stationary ρ e θ p u)) x := by
  have hz : PhaseDrag.Law (0 : Unit → Unit → ℝ) := ⟨fun _ _ => rfl,fun _ _ => le_rfl⟩
  refine ⟨⟨hz,hz,fun i => ?_⟩,fun _ hs => ?_⟩
  · have hr : resistance (single (stationary ρ e θ p u)) x i = 0 := by
      funext j
      simp [resistance,single,PhaseDrag.force,PhaseDrag.lap]
    have he : energySource (single (stationary ρ e θ p u)) x i = 0 := by
      simp [energySource,single,PhaseDrag.lap]
    rw [hr,he]
    exact Interface.homogeneous_equations h potential_zero x
  exact (Bool.false_ne_true hs).elim

theorem single_smooth (q : Qty) (k : Slot) :
    ContDiff ℝ 1 (row (stationary ρ e θ p u) q k) := by
  have h := Interface.homogeneous_smooth (ρ:=ρ) (e:=e) (θ:=θ) (p:=p)
    (v:=axialVector u) (F:=eye) (W:=fun _ => 0) (P:=fun _ _ _ => 0) (isSolid:=false) k
  cases q with
  | mass => exact h.1
  | impulse i => exact h.2.1 i
  | energy => exact h.2.2.1
  | caloric => exact h.2.2.2
  | column | strain => exact contDiff_const

theorem sample_smooth : SmoothFlux sampleMesh :=
  fun _ q => ⟨fun k => single_smooth q k,fun k => single_smooth q k⟩

theorem sample_bulk (U : Set X) : OnBulk Flow.Interior sampleMesh U := by
  apply bulk_iff.mpr
  exact ⟨Filter.Eventually.of_forall fun x _ => single_interior one_pos x,
    Filter.Eventually.of_forall fun x _ => single_interior (by norm_num : (0:ℝ) < 3/2) x⟩

theorem sample_label (h : SameEnergy g) (v : Interface.Caloric) (U : Set X) :
    OnEdges (Labelled (fun _ => known g v) (sampleLoads g)) sampleMesh U :=
  ⟨trivial,trivial,Filter.Eventually.of_forall fun y _ _ => pair_label h (face wall y) v⟩

theorem sample_system (h : SameEnergy g) (U : Set X) :
    CoupledLaw sampleMesh (sampleLoads g) U := by
  refine ⟨sample_bulk U,trivial,trivial,Filter.Eventually.of_forall fun y _ => ?_⟩
  exact ⟨fun _ _ => rfl,fun _ => ⟨pair_joint h (face wall y),
    fun _ hs => (Bool.false_ne_true hs).elim⟩⟩

theorem single_zero :
    let m := single (stationary ρ e θ p u)
    compression m = 0 ∧ drag m = 0 ∧ fluid m = 0 ∧ solid m = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext x <;>
    simp [compression,drag,fluid,solid,Coupled.loss,single,reversible,viscosity,diss,
      stationary,Interface.homogeneous,PhaseDrag.heat,Coupled.trace,Coupled.grad,dx]

theorem single_nice :
    let m := single (stationary ρ e θ p u)
    Nice (compression m) ∧ Nice (drag m) ∧ Nice (fluid m) ∧ Nice (solid m) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := single_zero (ρ:=ρ) (e:=e) (θ:=θ) (p:=p) (u:=u)
  dsimp only
  rw [h₁,h₂,h₃,h₄]
  exact ⟨nice continuous_zero,nice continuous_zero,nice continuous_zero,nice continuous_zero⟩

theorem sample_regular (g : EOS) : MeasurableHeat sampleMesh (sampleLoads g) := by
  have hl := single_nice (ρ:=1) (e:=4) (θ:=1) (p:=1) (u:=3)
  have hr := single_nice (ρ:=3/2) (e:=29/6) (θ:=8/3) (p:=4) (u:=2)
  refine ⟨⟨hl.1,hr.1⟩,⟨hl.2.1,hr.2.1⟩,⟨hl.2.2.1,hr.2.2.1⟩,⟨hl.2.2.2,hr.2.2.2⟩,
    ⟨trivial,trivial,?_⟩,⟨trivial,trivial,?_⟩,⟨trivial,trivial,?_⟩⟩ <;>
    simp [Function.comp_def,pressure,front,sliding,sampleLoads] <;> exact nice continuous_const

theorem sample_field (h : SameEnergy g) (v : Interface.Caloric) (U : Set X) :
    RegularField (fun _ => known g v) sampleMesh U :=
  regular_iff.mpr ⟨sampleLoads g,sample_system h U,sample_label h v U,sample_regular g⟩

theorem sample_sources {g' : EOS} (h : SameEnergy g) (k : SameEnergy g')
    (i : Unit) (q : Qty) (φ : Scalar) :
    account (source i q) (rhs (sampleLoads g) i q) sampleMesh φ =
    account (source i q) (rhs (sampleLoads g') i q) sampleMesh φ := by
  have he (G : EOS) (t : SameEnergy G) :
      account (density (flux i q)) (jump (flux i q)) sampleMesh φ =
        account (source i q) (rhs (sampleLoads G) i q) sampleMesh φ := by
    have hh := sample_system t univ
    exact account_congr (phase_data (localized hh)
      (edges_mono hh.2 fun _ hj => hj.1) i q) (subset_univ _)
  exact (he _ h).symm.trans (he _ k)

end Kasumi.Impact.Atlas.Resolved
#print axioms Kasumi.Impact.Atlas.Resolved.single_interior
#print axioms Kasumi.Impact.Atlas.Resolved.single_smooth
#print axioms Kasumi.Impact.Atlas.Resolved.sample_smooth
#print axioms Kasumi.Impact.Atlas.Resolved.sample_bulk
#print axioms Kasumi.Impact.Atlas.Resolved.sample_label
#print axioms Kasumi.Impact.Atlas.Resolved.sample_system
#print axioms Kasumi.Impact.Atlas.Resolved.single_zero
#print axioms Kasumi.Impact.Atlas.Resolved.single_nice
#print axioms Kasumi.Impact.Atlas.Resolved.sample_regular
#print axioms Kasumi.Impact.Atlas.Resolved.sample_field
#print axioms Kasumi.Impact.Atlas.Resolved.sample_sources
