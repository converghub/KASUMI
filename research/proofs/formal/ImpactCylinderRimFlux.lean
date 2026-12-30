import ImpactCylinderRimGas

/-! Realization by actual bulk solutions in the Atlas model. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Flow

def idealLaw : StiffPhase.EOS := ⟨2,0,0,1,by norm_num,le_rfl,one_pos⟩

def idealBody (g : Gas) : Body :=
  Interface.homogeneous g.ρ (g.p/g.ρ) (g.p/g.ρ) g.p g.v eye (fun _ => 0) (fun _ _ _ => 0) false

def idealTrace (g : Gas) : NormalTrace.State Axis := ⟨g.ρ,g.p,g.v,g.density,g.pressure⟩
def idealState (g : Gas) : Flow.State Unit := Resolved.single (idealBody g)
def trialPair (l r : Gas) : Flow.Mesh Unit :=
  .split Resolved.wall (.leaf (idealState l)) (.leaf (idealState r))

theorem trial_thermo (g : Gas) (x : X) :
    Seam.Gas idealLaw (idealBody g) x (idealTrace g) ∧
      Resolved.Temperature idealLaw (idealBody g) x ∧ 0 < (idealBody g).θ x := by
  refine ⟨⟨rfl,rfl,rfl,?_,?_,rfl,fun i j => ?_,rfl⟩,?_,div_pos g.pressure g.density⟩
  · simp [idealBody,Interface.homogeneous,FrontHeat.p,idealTrace,idealLaw]
  · norm_num [idealBody,Interface.homogeneous,FrontHeat.U,idealTrace,idealLaw,
      mul_div_cancel₀ _ g.density.ne']
  · simp [idealBody,Interface.homogeneous_stress,elastic]
    rfl
  norm_num [Resolved.Temperature,idealBody,Interface.homogeneous,idealLaw]

theorem trial_inside (g : Gas) (x : X) : Flow.Interior (idealState g) x := by
  have hz : PhaseDrag.Law (0 : Unit → Unit → ℝ) := ⟨fun _ _ => rfl,fun _ _ => le_rfl⟩
  refine ⟨⟨hz,hz,fun i => ?_⟩,fun _ hs => ?_⟩
  · have hr : resistance (idealState g) x i = 0 := by
      funext j
      simp [resistance,idealState,Resolved.single,PhaseDrag.force,PhaseDrag.lap]
    have he : energySource (idealState g) x i = 0 := by
      simp [energySource,idealState,Resolved.single,PhaseDrag.lap]
    rw [hr,he]
    exact Interface.homogeneous_equations g.density potential_zero x
  exact (Bool.false_ne_true hs).elim

theorem trial_regular (l r : Gas) :
    Boost.Spatial (trialPair l r) ∧ SmoothFlux (trialPair l r) ∧
      OnBulk Flow.Interior (trialPair l r) univ := by
  refine ⟨⟨one_ne_zero,trivial,trivial⟩,?_,bulk_iff.mpr ⟨Eventually.of_forall fun x _ =>
    trial_inside l x,Eventually.of_forall fun x _ => trial_inside r x⟩⟩
  have hs (g : Gas) (q : Qty) (k : Slot) :
      ContDiff ℝ 1 (row (idealBody g) q k) := by
    have h := Interface.homogeneous_smooth (ρ:=g.ρ) (e:=g.p/g.ρ) (θ:=g.p/g.ρ) (p:=g.p)
      (v:=g.v) (F:=eye) (W:=fun _ => 0) (P:=fun _ _ _ => 0) (isSolid:=false) k
    cases q with
    | mass => exact h.1
    | impulse i => exact h.2.1 i
    | energy => exact h.2.2.1
    | caloric => exact h.2.2.2
    | column | strain => exact contDiff_const
  exact fun _ q => ⟨hs l q,hs r q⟩

def trialThrough (g : Gas) (x : X) (q : Qty) := normal (summed q) Resolved.wall (idealState g) x

theorem trial_trace (g : Gas) (x : X) :
    trialThrough g x .energy = (gasFlux g).1 ∧
    (∀ i, trialThrough g x (.impulse i) = (gasFlux g).2.1 i) ∧
    trialThrough g x .mass = (gasFlux g).2.2 := by
  have h (q : Qty) : trialThrough g x q =
      Interface.normal (row (idealBody g) q) x Resolved.axis 0 := by
    have hu : summed q (idealState g) = row (idealBody g) q := by
      funext k y
      simp [summed,flux,idealState,Resolved.single]
    unfold trialThrough normal
    rw [hu]
    exact (area_normal (Resolved.wall_frame x) _).trans (one_mul _)
  obtain ⟨hm,hp,he⟩ := Interface.normal_gas (trial_thermo g x).1 Resolved.axis 0
  refine ⟨(h _).trans (he.trans ?_),fun i => (h _).trans ((hp i).trans ?_),
    (h _).trans (hm.trans ?_)⟩
  all_goals norm_num [NormalTrace.j,NormalTrace.u,Resolved.axis,Resolved.axialVector,
    FrontHeat.p,FrontHeat.E,FrontHeat.U,idealLaw,idealTrace,gasFlux,dot,Fin.sum_univ_three]
  all_goals ring

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.trial_thermo
#print axioms Kasumi.Impact.Atlas.Cylinder.trial_inside
#print axioms Kasumi.Impact.Atlas.Cylinder.trial_regular
#print axioms Kasumi.Impact.Atlas.Cylinder.trial_trace
