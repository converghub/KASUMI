import ImpactInterfaceConduction
import ImpactInterfaceMotion
import ImpactInterfaceRange
import ImpactInterfaceSphere

/-! Moving-interface balances for the currents of the coupled model. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled PhaseAffine

/-- The surface load is uniquely determined even if there is more than
one interface description. The same statement holds for combined heat. -/
theorem unique_load {l r : Body} {x : X} {ν f g : Vec}
    {D c s j e c' s' j' e' : ℝ} (hn : dot ν ν = 1)
    (h : Law l r x ν D c s j f e) (h' : Law l r x ν D c' s' j' g e') :
    f = g ∧ e = e' ∧ c+s+j = c'+s'+j' := by
  obtain ⟨_,p,t,q,_⟩ := jump hn h
  obtain ⟨_,p',t',q',_⟩ := jump hn h'
  exact ⟨funext fun i => (p i).symm.trans (p' i),t.symm.trans t',q.symm.trans q'⟩

/-- Equations on both sides and every conservative jump are shared
throughout the ambiguity interval. The two fields and the caloric second
derivatives are fixed. Only nonnegative reversible work is considered,
and the caloric law away from the traces can vary. -/
theorem resolved_fields (A : Crystal) {ν : Vec} (hn : dot ν ν = 1) (v : Vec)
    {d : ℝ} (hd : 0 < d) (hu : d < 1) (hw : A.p * d < A.T) :
    let l := crystal A ν v 0
    let r := crystal A ν v d
    let D := speed A ν v d
    let H := totalHeat A d
    0 < H ∧
    (∀ x, Equations l x 0 0 ∧ Equations r x 0 0 ∧ conservative l r x ν D ∧
      normal (thermal r) x ν D - normal (thermal l) x ν D = H) ∧
    (∀ q, possible A ν v d q ↔ 0 ≤ q ∧ q ≤ H) ∧
    (∀ y, (∀ q, possible A ν v d q → |q-y| ≤ H / 2) ↔ y = H / 2) := by
  refine ⟨totalHeat_pos A hd,fun x => ?_,heat_range A v hn hd hu hw,
    optimal_center A v hn hd hu hw⟩
  obtain ⟨hl,hr,_,_,_,_,hq⟩ := (shock_family A v hn hd hu).2.2 x
  have t := crystal_front A v hn hd hu x
  have hc := ((solid_characterization hn t.left t.right t.potential t.commonW t.commonP
    t.crossing).mp t).1
  exact ⟨hl,hr,hc,hq⟩

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.unique_load
#print axioms Kasumi.Impact.Interface.resolved_fields
