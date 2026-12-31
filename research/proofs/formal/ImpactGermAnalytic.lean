import ImpactGermMixed
import Mathlib.Analysis.Analytic.Uniqueness

/-! A precise limitation of the smooth construction. Analyticity
along either one of two one-dimensional paths restores uniqueness
from a single trace germ. Joint analyticity is unnecessary. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Coupled PhaseAffine Set

def analyticIsochore (l r : Body) (x : X) (ν : Vec) (D : ℝ) (u : Caloric) (a b : ℝ) :=
  AnalyticOnNhd ℝ (u.U (mixed l r x ν D a b).1) (uIcc a b)

def analyticIsentrope (l r : Body) (x : X) (ν : Vec) (D : ℝ) (u : Caloric) (a b : ℝ) :=
  AnalyticOnNhd ℝ (fun t => u.U t (mixed l r x ν D a b).2) (uIcc (volume l x) (volume r x))

variable {l r : Body} {x : X} {ν : Vec} {D a b : ℝ} {u v : Caloric}

theorem analytic_downstream (h : SolidFront l r x ν D u a b)
    (h' : SolidFront l r x ν D v a b) (hu : analyticIsochore l r x ν D u a b)
    (hv : analyticIsochore l r x ν D v a b)
    (he : Agrees u v (mixed l r x ν D a b).1 (outletEntropy l x ν D a b)) :
    heating l r x ν D v a b = heating l r x ν D u a b := by
  have hb : outletEntropy l x ν D a b ∈ uIcc a b := by
    unfold outletEntropy
    split
    · exact right_mem_uIcc
    exact left_mem_uIcc
  have ha : (mixed l r x ν D a b).2 ∈ uIcc a b := by
    unfold mixed
    split
    · exact left_mem_uIcc
    exact right_mem_uIcc
  exact (heat_eq_iff h h').mpr (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hv hu
    isPreconnected_uIcc hb (entropy_slice he) ha)

theorem analytic_upstream (h : SolidFront l r x ν D u a b)
    (h' : SolidFront l r x ν D v a b) (hu : analyticIsentrope l r x ν D u a b)
    (hv : analyticIsentrope l r x ν D v a b)
    (he : Agrees u v (inletVolume l r x ν D) (mixed l r x ν D a b).2) :
    heating l r x ν D v a b = heating l r x ν D u a b := by
  have ha : inletVolume l r x ν D ∈ uIcc (volume l x) (volume r x) := by
    unfold inletVolume
    split
    · exact left_mem_uIcc
    exact right_mem_uIcc
  have hb : (mixed l r x ν D a b).1 ∈ uIcc (volume l x) (volume r x) := by
    unfold mixed
    split
    · exact right_mem_uIcc
    exact left_mem_uIcc
  exact (heat_eq_iff h h').mpr (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hv hu
    isPreconnected_uIcc ha (volume_slice he) hb)

theorem analytic_split (h : SolidFront l r x ν D u a b)
    (ha : Alternative l r x ν D u v a b)
    (hp : (analyticIsochore l r x ν D u a b ∧ analyticIsochore l r x ν D v a b) ∨
      (analyticIsentrope l r x ν D u a b ∧ analyticIsentrope l r x ν D v a b)) :
    heating l r x ν D v a b = heating l r x ν D u a b ∧
    isentropic l r x ν D v a b = isentropic l r x ν D u a b := by
  have he : heating l r x ν D v a b = heating l r x ν D u a b := by
    rcases hp with ⟨hu,hv⟩|⟨hu,hv⟩
    · apply analytic_downstream h ha.front hu hv
      unfold mixed outletEntropy
      split
      · exact ha.right
      exact ha.left
    apply analytic_upstream h ha.front hu hv
    unfold inletVolume mixed
    split
    · exact ha.left
    exact ha.right
  refine ⟨he,?_⟩
  rw [split ha,he,solid_thermal h,add_sub_cancel_right]

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.analytic_downstream
#print axioms Kasumi.Impact.Interface.Germ.analytic_upstream
#print axioms Kasumi.Impact.Interface.Germ.analytic_split
