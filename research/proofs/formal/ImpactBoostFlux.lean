import ImpactBoostCurrent

/-! Changes of the physical currents before taking any derivatives.
Total energy mixes with all three momentum currents and mass. The
deformation flux mixes with the corresponding material column. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine Finset

variable (c : Vec) (b : Body)

def energyMix : Current :=
  addScaled (addScaled (total b) (dot c c / 2) (mass b)) 1 (weighted c (momentum b))

theorem mass_body : mass (body c b) = carry c (mass b) := by
  funext k x
  cases k using Fin.cases <;>
    simp only [mass,carry,body,Function.comp_apply,Pi.add_apply,Fin.cases_zero,Fin.cases_succ] <;>
    ring

theorem thermal_body : thermal (body c b) = carry c (thermal b) := by
  funext k x
  rw [thermal,mass_body]
  simp only [thermal,carry,body,Function.comp_apply,Fin.cases_zero]
  ring

theorem traction_body (i : Axis) (k : Slot) (x : X) :
    traction (body c b) i k x = traction b i k (pull c x) := by
  rw [traction,stress_body]
  rfl

theorem momentum_body (i : Axis) :
    momentum (body c b) i = carry c (addScaled (momentum b i) (c i) (mass b)) := by
  funext k x
  rw [momentum,mass_body,traction_body]
  simp only [carry,addScaled,momentum,traction,Fin.cases_zero,body,Pi.add_apply]
  ring

theorem kinetic_body (x : X) :
    kinetic (body c b) x = kinetic b (pull c x) + dot c (b.v (pull c x)) + dot c c / 2 := by
  simp only [kinetic,dot,body,Pi.add_apply,sum_div,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem energy_value (k : Slot) (x : X) :
    energyMix c b k x =
      thermal b k x + mass b k x *
        (b.W (b.F x) + (kinetic b x + dot c (b.v x) + dot c c / 2)) -
      ∑ i, traction b i k x * (b.v x i + c i) := by
  simp only [energyMix,addScaled,weighted,one_mul,total_formula,momentum,dot,
    mul_sub,sum_sub_distrib,mul_add,sum_add_distrib,
    mul_left_comm (c _) (mass b k x),←mul_sum,mul_comm (c _) (traction b _ k x)]
  ring

theorem total_body : total (body c b) = carry c (energyMix c b) := by
  funext k x
  rw [total_formula,thermal_body,mass_body,kinetic_body]
  simp only [carry,energy_value,traction_body]
  simp only [body,Function.comp_apply,Pi.add_apply,traction,Fin.cases_zero,zero_mul,sum_const_zero]
  ring

theorem column_body (a : Axis) :
    Piola.column (body c b) a = carry c (Piola.column b a) := by
  funext k x
  simp only [carry,Piola.column_time,mul_zero,add_zero]
  rfl

theorem evolution_body (i a : Axis) :
    Piola.evolution (body c b) i a =
      carry c (addScaled (Piola.evolution b i a) (-c i) (Piola.column b a)) := by
  funext k x
  rw [Piola.evolution,mass_body,column_body]
  simp only [carry,addScaled,Piola.evolution,Piola.column_time,body,Function.comp_apply,
    Pi.add_apply]
  ring

theorem advect_body (x : X) :
    advect (body c b) x = advect b (pull c x) := by
  funext i a
  rw [advect,mass_body]
  exact transport_carry c (mass b) (fun y => b.F y i a) x

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.mass_body
#print axioms Kasumi.Impact.Atlas.Boost.thermal_body
#print axioms Kasumi.Impact.Atlas.Boost.traction_body
#print axioms Kasumi.Impact.Atlas.Boost.momentum_body
#print axioms Kasumi.Impact.Atlas.Boost.kinetic_body
#print axioms Kasumi.Impact.Atlas.Boost.energy_value
#print axioms Kasumi.Impact.Atlas.Boost.total_body
#print axioms Kasumi.Impact.Atlas.Boost.column_body
#print axioms Kasumi.Impact.Atlas.Boost.evolution_body
#print axioms Kasumi.Impact.Atlas.Boost.advect_body
