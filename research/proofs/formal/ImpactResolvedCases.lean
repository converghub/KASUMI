import ImpactResolvedJoint

/-! Degenerate constructors can describe the same event. It is the rates
that are determined. Geometry detects instantaneous faces. Mass flux
separates material surfaces from crossings. Density and caloric-energy
changes detect which crossings require a constitutive calculation. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Resolved
open Coupled PhaseAffine Flow

variable {M : Model} {G : Graph} {x : X} {l r : Body} {u : Rates} {n : Vec} {D A : ℝ}

theorem moving_space (hf : Frame G x n D A) : space G x ≠ 0 := by
  intro hz
  have hn : n = 0 := by
    funext i
    exact (mul_eq_zero.mp ((hf.spatial i).symm.trans (congrFun hz i))).resolve_left hf.area.ne'
  have ht := hf.unit
  simp [hn,dot] at ht

theorem clock_iff (h : Joint G x l r u) :
    space G x = 0 ↔ Instant G x l r ∧ u = silent := by
  refine ⟨?_,fun t => t.1.clock⟩
  intro he
  cases h with
  | time t => exact ⟨t,rfl⟩
  | moving f _ => exact (moving_space f he).elim

theorem pass_silent (h : Joint G x l r u)
    (hs : Seam.state l x = Seam.state r x) (he : l.e x = r.e x) : u = silent := by
  by_cases hx : space G x = 0
  · exact ((clock_iff h).mp hx).2
  obtain ⟨M,hM⟩ := joint_iff.mp h
  obtain ⟨n,D,A,hf⟩ := frame_exists G x hx
  rw [point_unique hM (.pass hf hs he)]
  simp [physical,silent]

theorem material_rates (h : Joint G x l r u) (hm : carrier G x l = 0) :
    u.shock = 0 ∧ u.work = 0 ∧ u.slip = transfer G x l r .caloric := by
  obtain ⟨M,hM⟩ := joint_iff.mp h
  rw [←recover_exact hM]
  simp [recover,traceSlip,no_flux M r hm,hm]

theorem crossing_rates (h : Joint G x l r u) (hm : carrier G x l ≠ 0) :
    u.slip = 0 ∧ u.force = 0 ∧ u.power = 0 := by
  cases h with
  | time _ => exact ⟨rfl,rfl,rfl⟩
  | moving f t =>
    cases t with
    | pass | front | solid => simp [physical]
    | @surface F a _ hn hw t =>
      have hv : l.v x = F.L.v := congrArg Contact.Trace.v a
      exact (hm (by
        rw [body_flux f,Interface.rate,hv,hn,hw,t.left,sub_self,mul_zero,mul_zero])).elim
    | slide t => exact (hm (by rw [body_flux f,(Interface.slide_mass t).1,mul_zero])).elim

theorem unchanged_silent (h : Joint G x l r u) (hm : carrier G x l ≠ 0)
    (hd : l.ρ x = r.ρ x) (he : l.e x = r.e x) : u = silent := by
  obtain ⟨M,hM⟩ := joint_iff.mp h
  have hz : u.shock = 0 := (shock_exact hM).symm.trans (unchanged M G hd he)
  obtain ⟨hj,hf,hp⟩ := crossing_rates h hm
  have hq : transfer G x l r .caloric = 0 := by
    cases h with
    | time t => exact (clock_transfer t).2.2.2
    | moving f t =>
      rw [transfer,row,row,area_normal f,area_normal f,Interface.normal_thermal,
        Interface.normal_thermal]
      cases t with
      | pass a _ =>
        have hv : l.v x = r.v x := congrArg Contact.Trace.v a
        have ht : l.q x = r.q x := congrArg Contact.Trace.q a
        simp [Interface.rate,hv,hd,he,ht]
      | front a b t =>
        have ht := (Interface.jump f.unit (.front a b t)).1
        rw [Interface.normal_mass,Interface.normal_mass] at ht
        rw [ht,he,a.adiabatic,b.adiabatic,sub_self]
      | solid t => rw [t.mass,t.left.adiabatic,t.right.adiabatic,he,sub_self]
      | @surface F a _ hn hw t =>
        have hv : l.v x = F.L.v := congrArg Contact.Trace.v a
        exact (hm (by
          rw [body_flux f,Interface.rate,hv,hn,hw,t.left,sub_self,mul_zero,mul_zero])).elim
      | slide t => exact (hm (by rw [body_flux f,(Interface.slide_mass t).1,mul_zero])).elim
  have hw := (joint_transfer h).1.heat
  rw [hz,hj,add_zero,add_zero,hq] at hw
  cases u
  simp_all only [silent,Rates.mk.injEq,←hw,hz,hj,hf,hp,and_self]

def SolidCrossing (M : Model) (G : Graph) (x : X) (l r : Body) :=
  ∃ n D A u a b, Frame G x n D A ∧ Interface.SolidFront l r x n D u a b ∧
    (l.ρ x ≠ r.ρ x → Represents M.solid u)

def FluidCrossing (M : Model) (G : Graph) (x : X) (l r : Body) :=
  ∃ n D A g a b, Frame G x n D A ∧ Interface.Gas g l x a n ∧ Interface.Gas g r x b n ∧
    FrontHeat.Oriented g n D a b ∧ a.p ≠ b.p ∧ Calibrated M.gas g l r x

theorem crossing_kind (h : GivenEOS M G x l r u) (hm : carrier G x l ≠ 0)
    (ha : ¬ (l.ρ x = r.ρ x ∧ l.e x = r.e x)) :
    if l.solid then SolidCrossing M G x l r else FluidCrossing M G x l r := by
  cases h with
  | time t => exact (ha ⟨t.density.symm,t.caloric.symm⟩).elim
  | pass _ t e => exact (ha ⟨congrArg Contact.Trace.ρ t,e⟩).elim
  | solid f t hc =>
    rw [t.left.solid,if_pos rfl]
    exact ⟨_,_,_,_,_,_,f,t,hc⟩
  | @front n D A f g a b hl hr t hc =>
    rw [hl.fluid,if_neg (by decide)]
    have hp : a.p ≠ b.p := by
      intro he
      have hj := right_ne_zero_of_mul (show A * NormalTrace.j n D a ≠ 0 by
        rw [←measured_flux f hl]
        exact hm)
      have hd := (FrontHeat.equal_pressure (FrontHeat.admissibility.mp t).1 he).resolve_right hj
      refine ha ⟨hl.density.trans (hd.trans hr.density.symm),?_⟩
      have el := hl.energy
      have er := hr.energy
      rw [hl.density,FrontHeat.U,hd,he] at el
      rw [hr.density,FrontHeat.U] at er
      exact mul_left_cancel₀ b.density.ne' (el.trans er.symm)
    exact ⟨_,_,_,_,_,_,f,hl,hr,t,hp,hc hp⟩
  | @surface n D A f F a _ hn hw t =>
    have hv : l.v x = F.L.v := congrArg Contact.Trace.v a
    exact (hm (by
      rw [body_flux f,Interface.rate,hv,hn,hw,t.left,sub_self,mul_zero,mul_zero])).elim
  | slide f t => exact (hm (by rw [body_flux f,(Interface.slide_mass t).1,mul_zero])).elim

end Kasumi.Impact.Atlas.Resolved
#print axioms Kasumi.Impact.Atlas.Resolved.moving_space
#print axioms Kasumi.Impact.Atlas.Resolved.clock_iff
#print axioms Kasumi.Impact.Atlas.Resolved.pass_silent
#print axioms Kasumi.Impact.Atlas.Resolved.material_rates
#print axioms Kasumi.Impact.Atlas.Resolved.crossing_rates
#print axioms Kasumi.Impact.Atlas.Resolved.unchanged_silent
#print axioms Kasumi.Impact.Atlas.Resolved.crossing_kind
