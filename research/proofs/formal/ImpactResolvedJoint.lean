import ImpactResolvedSolid

/-! Constitutive information is indexed by material. It does not specify
a branch of the interface law, the front direction or any load.
The projection to Joint is exact when calibration is allowed to vary
at a point. The same calibration must serve all observed points of a
phase for the global identification theorem. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Resolved
open Coupled PhaseAffine Flow
open Interface (Caloric)

structure Model where
  gas : GasDatum
  solid : Caloric

def known (g : StiffPhase.EOS) (u : Caloric) : Model := ⟨.material g,u⟩

inductive GivenEOS (M : Model) (G : Graph) (x : X) (l r : Body) : Rates → Prop
  | time (h : Instant G x l r) : GivenEOS M G x l r silent
  | pass {n : Vec} {D A : ℝ} (frame : Frame G x n D A)
      (h : Seam.state l x = Seam.state r x) (e : l.e x = r.e x) :
      GivenEOS M G x l r (physical A 0 0 0 0 0)
  | front {n : Vec} {D A : ℝ} (frame : Frame G x n D A)
      {g : StiffPhase.EOS} {a b : NormalTrace.State Axis}
      (left : Interface.Gas g l x a n) (right : Interface.Gas g r x b n)
      (law : FrontHeat.Oriented g n D a b)
      (fit : a.p ≠ b.p → Calibrated M.gas g l r x) :
      GivenEOS M G x l r (physical A (FrontHeat.revBoth g n D a b)
        (FrontHeat.shockBoth g n D a b) 0 0 0)
  | surface {n : Vec} {D A : ℝ} (frame : Frame G x n D A) {F : Contact.Face}
      (left : Seam.state l x = F.L) (right : Seam.state r x = F.R)
      (hn : n = F.n) (hw : D = dot F.n F.w) (law : Contact.Law F) :
      GivenEOS M G x l r (physical A 0 0 (Contact.slip F)
        (Interface.capillary n F.γ F.κ) (Interface.surfacePower D F.γ F.κ))
  | solid {n : Vec} {D A : ℝ} (frame : Frame G x n D A) {u : Caloric} {a b : ℝ}
      (h : Interface.SolidFront l r x n D u a b)
      (fit : l.ρ x ≠ r.ρ x → Represents M.solid u) :
      GivenEOS M G x l r (physical A (Interface.isentropic l r x n D u a b)
        (Interface.heating l r x n D u a b) 0 0 0)
  | slide {n : Vec} {D A : ℝ} (frame : Frame G x n D A) {B : Interface.Boundary}
      (h : Interface.Slide B l r x n D) :
      GivenEOS M G x l r (physical A 0 0 (Interface.sliding B l r x)
        (Interface.capillary n B.γ B.κ) (Interface.surfacePower D B.γ B.κ))

variable {M : Model} {G : Graph} {x : X} {l r : Body} {u v : Rates}

theorem forget (h : GivenEOS M G x l r u) : Joint G x l r u := by
  cases h with
  | time ht => exact .time ht
  | pass f t e => exact .moving f (.pass t e)
  | front f a b t _ => exact .moving f (.front a b t)
  | solid f t _ => exact .moving f (.solid t)
  | surface f a b hn hw t => exact .moving f (.surface a b hn hw t)
  | slide f t => exact .moving f (.slide t)

theorem joint_iff : Joint G x l r u ↔ ∃ M, GivenEOS M G x l r u := by
  refine ⟨?_,fun ⟨_,h⟩ => forget h⟩
  let unused : Caloric := ⟨fun _ s => s,fun _ _ => strictMono_id⟩
  let base : Model := ⟨.temperatures,unused⟩
  intro h
  cases h with
  | time ht => exact ⟨base,.time ht⟩
  | moving f t =>
    cases t with
    | pass t e => exact ⟨base,.pass f t e⟩
    | @front g _ _ a b t => exact ⟨known g unused,.front f a b t (fun _ => rfl)⟩
    | @solid w _ _ t => exact ⟨⟨.temperatures,w⟩,.solid f t (fun _ => represents_self w)⟩
    | surface a b hn hw t => exact ⟨base,.surface f a b hn hw t⟩
    | slide t => exact ⟨base,.slide f t⟩

def traceShock (M : Model) (G : Graph) (x : X) (l r : Body) :=
  if l.solid then solidShock M.solid l r x (carrier G x l)
  else gasShock M.gas l r x (carrier G x l)

def traceSlip (G : Graph) (x : X) (l r : Body) :=
  if carrier G x l = 0 then transfer G x l r .caloric else 0

def recover (M : Model) (G : Graph) (x : X) (l r : Body) : Rates :=
  let s := traceShock M G x l r
  let j := traceSlip G x l r
  ⟨transfer G x l r .caloric - s - j,s,j,
    fun i => transfer G x l r (.impulse i),transfer G x l r .energy⟩

theorem no_flux (M : Model) (r : Body) (hm : carrier G x l = 0) :
    traceShock M G x l r = 0 := by
  simp only [traceShock,hm,solid_zero,gas_zero,ite_self]

theorem unchanged (M : Model) (G : Graph) (hd : l.ρ x = r.ρ x) (he : l.e x = r.e x) :
    traceShock M G x l r = 0 := by
  simp [traceShock,solidShock,gasShock,hd,he]

theorem shock_exact (h : GivenEOS M G x l r u) : traceShock M G x l r = u.shock := by
  cases h with
  | time ht => exact unchanged M G ht.density.symm ht.caloric.symm
  | pass f t e =>
    have hd : l.ρ x = r.ρ x := congrArg Contact.Trace.ρ t
    rw [unchanged M G hd e,physical,mul_zero]
  | front f a b t hc =>
    rw [traceShock,a.fluid,if_neg (by decide),gas_exact f a b t hc]
    rfl
  | solid f t hc =>
    rw [traceShock,t.left.solid,if_pos rfl,solid_exact f t hc]
    rfl
  | @surface n D A f F a _ hn hw t =>
    have hv : l.v x = F.L.v := congrArg Contact.Trace.v a
    have hm : carrier G x l = 0 := by
      rw [body_flux f,Interface.rate,hv,hn,hw,t.left,sub_self,mul_zero,mul_zero]
    rw [no_flux M r hm,physical,mul_zero]
  | slide f t =>
    have hm : carrier G x l = 0 := by
      rw [body_flux f,(Interface.slide_mass t).1,mul_zero]
    rw [no_flux M r hm,physical,mul_zero]

theorem recover_exact (h : GivenEOS M G x l r u) : recover M G x l r = u := by
  have hf := forget h
  have ht := (joint_transfer hf).1
  have hj : traceSlip G x l r = u.slip := (observe_slip hf).symm
  have hw : transfer G x l r .caloric - u.shock - u.slip = u.work := by
    rw [ht.heat]
    ring
  simp only [recover,shock_exact h,hj,hw,ht.impulse,ht.energy]

theorem point_unique (h : GivenEOS M G x l r u) (k : GivenEOS M G x l r v) : u = v :=
  (recover_exact h).symm.trans (recover_exact k)

end Kasumi.Impact.Atlas.Resolved
#print axioms Kasumi.Impact.Atlas.Resolved.forget
#print axioms Kasumi.Impact.Atlas.Resolved.joint_iff
#print axioms Kasumi.Impact.Atlas.Resolved.no_flux
#print axioms Kasumi.Impact.Atlas.Resolved.unchanged
#print axioms Kasumi.Impact.Atlas.Resolved.shock_exact
#print axioms Kasumi.Impact.Atlas.Resolved.recover_exact
#print axioms Kasumi.Impact.Atlas.Resolved.point_unique
