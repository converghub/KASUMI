import ImpactInterfacePiola

/-! Identifiability at a point where the constitutive branch is unknown.
Nonzero mass flux excludes sliding. At zero mass flux all thermal input
is sliding. This argument does not require the equation of state. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled PhaseAffine

variable {l r : Body} {x : X} {ν : Vec} {D c s j e : ℝ} {f : Vec}

theorem slip_observable (hn : dot ν ν = 1) (h : Law l r x ν D c s j f e) :
    j = if normal (mass l) x ν D = 0 then
      normal (thermal r) x ν D - normal (thermal l) x ν D else 0 := by
  obtain ⟨m,_,_,q,_⟩ := jump hn h
  cases h with
  | pass =>
    rw [q]
    simp
  | front a b _ =>
    split
    · rename_i h0
      have hr := m.trans h0
      rw [normal_mass] at h0 hr
      simp [normal_thermal,h0,hr,a.adiabatic,b.adiabatic]
    rfl
  | surface a _ n w t =>
    have hv : l.v x = _ := congrArg Contact.Trace.v a
    have hm : normal (mass l) x ν D = 0 := by
      rw [normal_mass,rate,hv,n,w,t.left,sub_self,mul_zero]
    rw [if_pos hm,q,zero_add,zero_add]
  | solid t => rw [normal_mass,if_neg t.crossing]
  | slide t => rw [normal_mass,(slide_mass t).1,if_pos rfl,q,zero_add,zero_add]

theorem slip_unique {c' s' j' e' : ℝ} {f' : Vec} (hn : dot ν ν = 1)
    (h : Law l r x ν D c s j f e) (h' : Law l r x ν D c' s' j' f' e') :
    j = j' ∧ c + s = c' + s' := by
  have hj := (slip_observable hn h).trans (slip_observable hn h').symm
  have hq := (jump hn h).2.2.2.1
  have hq' := (jump hn h').2.2.2.1
  rw [hj] at hq
  exact ⟨hj,add_right_cancel (hq.symm.trans hq')⟩

theorem solid_entropy_unique {B : Body} {u : Caloric} {a b : ℝ}
    (h : SolidState B x ν u a) (h' : SolidState B x ν u b) : a = b :=
  (u.increases _ (inv_pos.mpr h.density)).injective (h.energy.symm.trans h'.energy)

/-- A fixed caloric function and actual traces determine both terms on
the solid branch. No choice of upstream side has to be supplied. -/
theorem solid_split_unique {u : Caloric} {a b a' b' : ℝ}
    (h : SolidFront l r x ν D u a b) (h' : SolidFront l r x ν D u a' b') :
    isentropic l r x ν D u a b = isentropic l r x ν D u a' b' ∧
    heating l r x ν D u a b = heating l r x ν D u a' b' := by
  rw [solid_entropy_unique h.left h'.left,solid_entropy_unique h.right h'.right]
  exact ⟨rfl,rfl⟩

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.slip_observable
#print axioms Kasumi.Impact.Interface.slip_unique
#print axioms Kasumi.Impact.Interface.solid_entropy_unique
#print axioms Kasumi.Impact.Interface.solid_split_unique
