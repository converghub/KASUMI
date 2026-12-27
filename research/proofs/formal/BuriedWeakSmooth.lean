import BuriedWeakStrip
import BuriedLocal

/-! The field lifts here are actual formulas for the four smooth regions. No regularity hypothesis on the shock itself is imposed. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}

abbrev times (a : Range) := Icc 0 (window a)

structure Ready (a : Range) (w : Buried.Field) : Prop where
  solves : ∀ t ∈ times a, ∀ x, Local w t x
  smooth : ∃ R X Y Z : Jet (times a), R.val = (fun t _ => w.ρ t) ∧
    X.val = w.u ∧ Y.val = w.v ∧ Z.val = (fun t _ => w.a t)

theorem quiet_ready (a : Range) {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (u c m : ℝ) :
    Ready a (quiet hρ hp u c m) := by
  refine ⟨fun t _ x => uniform hρ hp u c m t x,?_⟩
  exact ⟨con ρ,con u,con c+con m*(space-con u*clock),con 0,rfl,rfl,rfl,rfl⟩

theorem thin_jet (ht : t ∈ times a) : ContinuousAt (fun z => -thin z*thin z) t := by
  have hc := (density_change ht.1).continuousAt
  exact hc.neg.mul hc

theorem amp_jet (ht : t ∈ times a) : ContinuousAt (fun z => -4/amp z) t :=
  continuousAt_const.div (slip_change ht).continuousAt (positive_amp ht).2.ne'

theorem exterior_ready (a : Range) (r : ℝ) : Ready a (ambient r) := by
  refine ⟨fun _ ht x => ambient_local ht r x,?_⟩
  let ρ : Jet (times a) := timeOnly thin (fun z => -thin z*thin z)
    (fun _ ht => density_change ht.1) (fun _ ht => thin_jet ht)
  let A₀ : Jet (times a) := timeOnly amp (fun z => -4/amp z)
    (fun _ ht => slip_change ht) (fun _ ht => amp_jet ht)
  exact ⟨ρ,ρ*(space-con (2*r)),con 0,A₀,rfl,rfl,rfl,rfl⟩

variable (h : Admits a p) (α r : ℝ)

theorem middle_ready : Ready a (middle h α) := quiet_ready ..
theorem inlet_ready : Ready a (inlet h α r) := quiet_ready ..
theorem buffer_ready : Ready a (buffer a α r) := quiet_ready ..

structure StateJet (J : Set ℝ) where
  rho : Jet J
  P : ℝ
  vel : V → Jet J

abbrev StateFunction := ℝ → ℝ → State V

def Represents {J : Set ℝ} (R : StateJet J) (q : StateFunction) : Prop :=
  ∀ t x, R.rho.val t x=(q t x).ρ ∧ R.P=(q t x).p ∧ ∀ k, (R.vel k).val t x=(q t x).v k

theorem state_jet (hw : Ready a w) (D : ℝ) (b : ℝ → ℝ) (z : ℝ) (i : I) :
    ∃ R : StateJet (times a), Represents R (fun t x => value D b z w t x i) := by
  obtain ⟨R,X,Y,Z,hR,hX,hY,hZ⟩ := hw.smooth
  refine ⟨⟨con (j i)*R,j i*w.p,![con D+X,con (b z)+Y+con (s i)*Z,con 0]⟩,?_⟩
  intro t x
  refine ⟨?_,rfl,?_⟩
  · simp [value,state,val_mul,val_const,hR]
  intro k
  fin_cases k <;> simp [value,state,val_add,val_mul,val_const,hX,hY,hZ]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.quiet_ready
#print axioms Kasumi.BuriedWeak.thin_jet
#print axioms Kasumi.BuriedWeak.amp_jet
#print axioms Kasumi.BuriedWeak.exterior_ready
#print axioms Kasumi.BuriedWeak.middle_ready
#print axioms Kasumi.BuriedWeak.inlet_ready
#print axioms Kasumi.BuriedWeak.buffer_ready
#print axioms Kasumi.BuriedWeak.state_jet
