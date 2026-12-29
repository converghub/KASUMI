import ImpactBoostBulk

/-! Pairwise resistance and heat exchange are internal to the mixture.
Individual total energy sources change by minus the work against
resistance, while each thermal source is unchanged. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine Finset

variable (c : Vec) (x : X) (b : Body)

theorem reversible_body : reversible (body c b) x = reversible b (pull c x) := by
  rw [reversible,grad_body]
  rfl

theorem viscosity_body : viscosity (body c b) x = viscosity b (pull c x) := by
  rw [viscosity,grad_body]
  rfl

variable {I : Type} [Fintype I] (m : Flow.State I)

theorem resistance_state : resistance (state c m) x = resistance m (pull c x) :=
  (PhaseDrag.translate (velocities m (pull c x)) c (m.resistance (pull c x))).1

theorem heat_state :
    PhaseDrag.heat (velocities (state c m) x) ((state c m).resistance x) =
      PhaseDrag.heat (velocities m (pull c x)) (m.resistance (pull c x)) :=
  (PhaseDrag.translate (velocities m (pull c x)) c (m.resistance (pull c x))).2

theorem energySource_state (i : I) :
    energySource (state c m) x i = energySource m (pull c x) i -
      dot c (resistance m (pull c x) i) := by
  have h := congrFun (heat_state c x m) i
  rw [PhaseDrag.local_power,PhaseDrag.local_power] at h
  have hr := resistance_state c x m
  unfold resistance at hr
  rw [hr] at h
  have hv : velocities (state c m) x i = velocities m (pull c x) i + c := rfl
  have hd (u v : Vec) : dot (u+c) v = dot u v + dot c v := by
    simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]
  rw [hv,hd] at h
  unfold energySource resistance
  have he : PhaseDrag.lap ((state c m).exchange x)
      (fun j => ((state c m).phase j).θ x) i =
      PhaseDrag.lap (m.exchange (pull c x)) (fun j => (m.phase j).θ (pull c x)) i := rfl
  rw [he]
  linarith only [h]

theorem current_state : current (state c m) = carry c (current m) := by
  funext k y
  have he (i : I) : thermal ((state c m).phase i) = carry c (thermal (m.phase i)) :=
    thermal_body c (m.phase i)
  simp only [current,he,carry,mul_sum,sum_add_distrib]

theorem compression_state : compression (state c m) x = compression m (pull c x) :=
  sum_congr rfl fun i _ => reversible_body c x (m.phase i)

theorem drag_state : drag (state c m) x = drag m (pull c x) := by
  unfold drag
  rw [heat_state]

theorem loss_state (s : Bool) : loss (state c m) s x = loss m s (pull c x) := by
  refine sum_congr rfl fun i _ => ?_
  change (if (m.phase i).solid = s then viscosity (body c (m.phase i)) x else 0) = _
  rw [viscosity_body]

theorem fluid_state : Flow.fluid (state c m) x = Flow.fluid m (pull c x) :=
  loss_state c x m false

theorem solid_state : Flow.solid (state c m) x = Flow.solid m (pull c x) :=
  loss_state c x m true

theorem volumeHeat_state : Flow.volumeHeat (state c m) x = Flow.volumeHeat m (pull c x) := by
  rw [Flow.volumeHeat,compression_state,drag_state,fluid_state,solid_state]
  rfl

theorem caloric_source (i : I) :
    Flow.source i .caloric (state c m) x = Flow.source i .caloric m (pull c x) := by
  have he : (state c m).phase i = body c (m.phase i) := rfl
  simp only [Flow.source,Flow.production,he,resistance_state,energySource_state,
    reversible_body,viscosity_body]
  simp only [body,Pi.add_apply,mul_add,sum_add_distrib,dot,
    mul_comm (resistance m (pull c x) i _) (c _)]
  ring

variable {x m}

theorem system (h : System m (pull c x)) : System (state c m) x := by
  refine ⟨h.pairs,h.exchange,fun i => ?_⟩
  rw [resistance_state,energySource_state]
  exact equations c (h.eqs i)

theorem interior (h : Flow.Interior m (pull c x)) : Flow.Interior (state c m) x :=
  ⟨system c h.1,fun i => solenoidal c (h.2 i)⟩

omit [Fintype I] in
theorem admissible (h : Flow.Admissible m (pull c x)) : Flow.Admissible (state c m) x := by
  refine ⟨h.pairs,h.exchange,fun i => ?_⟩
  have h' := h.material i
  refine ⟨regular c h'.toRegular,h'.density,h'.shear,h'.volume,fun hs j k => ?_⟩
  rw [show (state c m).phase i = body c (m.phase i) from rfl,advect_body,grad_body]
  exact h'.passive hs j k

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.reversible_body
#print axioms Kasumi.Impact.Atlas.Boost.viscosity_body
#print axioms Kasumi.Impact.Atlas.Boost.resistance_state
#print axioms Kasumi.Impact.Atlas.Boost.heat_state
#print axioms Kasumi.Impact.Atlas.Boost.energySource_state
#print axioms Kasumi.Impact.Atlas.Boost.current_state
#print axioms Kasumi.Impact.Atlas.Boost.compression_state
#print axioms Kasumi.Impact.Atlas.Boost.drag_state
#print axioms Kasumi.Impact.Atlas.Boost.loss_state
#print axioms Kasumi.Impact.Atlas.Boost.fluid_state
#print axioms Kasumi.Impact.Atlas.Boost.solid_state
#print axioms Kasumi.Impact.Atlas.Boost.volumeHeat_state
#print axioms Kasumi.Impact.Atlas.Boost.caloric_source
#print axioms Kasumi.Impact.Atlas.Boost.system
#print axioms Kasumi.Impact.Atlas.Boost.interior
#print axioms Kasumi.Impact.Atlas.Boost.admissible
