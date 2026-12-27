import BuriedWeakComponent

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
open EulerRay (Axis Rates)
open StiffPhase (EOS)

variable {J : Set ℝ}

def logarithm (A : Jet J) (hA : ∀ t x, 0 < A.val t x) : Jet J where
  val t x := Real.log (A.val t x)
  dt t x := A.dt t x/A.val t x
  dx t x := A.dx t x/A.val t x
  cv t ht x := (A.cv t ht x).log (hA t x).ne'
  ct t ht x := (A.ct t ht x).div (A.cv t ht x) (hA t x).ne'
  cx t ht x := (A.cx t ht x).div (A.cv t ht x) (hA t x).ne'
  chain := by
    intro a b z v d h ha hb
    convert (A.chain h ha hb).log (hA _ _).ne' using 1
    ring

def projection (n : Axis V) (R : StateJet J) :=
  con (n.ν 0)*R.vel 0 + con (n.ν 1)*R.vel 1 + con (n.ν 2)*R.vel 2

def inJet (e : EOS) (R : StateJet J) :=
  con (R.P/(e.γ-1)+e.pInf) + R.rho * con e.q

def totalJet (e : EOS) (R : StateJet J) :=
  inJet e R + R.rho*(R.vel 0*R.vel 0+R.vel 1*R.vel 1+R.vel 2*R.vel 2)*con ((2:ℝ)⁻¹)

def massJet (n : Axis V) (R : StateJet J) := R.rho*(projection n R - con n.D)

def streamJet (n : Axis V) (e : EOS) (R : StateJet J)
    (hR : ∀ t x, 0 < R.rho.val t x) : Kind → Jet J
  | .mass => massJet n R
  | .momentum k => massJet n R * R.vel k + con ((R.P-e.pInf)*n.ν k)
  | .energy => (projection n R-con n.D) * totalJet e R + con (R.P-e.pInf) * projection n R
  | .internal => (projection n R-con n.D) * inJet e R
  | .entropy => massJet n R * (con e.cv*(con (Real.log R.P) - con e.γ*logarithm R.rho hR))

variable (n : Axis V) (e : EOS) {R : StateJet J} {q : StateFunction} (h : Represents R q)
attribute [local simp] val_const val_add val_mul val_sub
include h

theorem projected : (projection n R).val t x = NormalTrace.u n.ν (q t x) := by
  simp [projection,NormalTrace.u,Fin.sum_univ_three,(h t x).2.2]

theorem in_val : (inJet e R).val t x = FrontHeat.U e (q t x) := by
  simp [inJet,FrontHeat.U,(h t x).1,(h t x).2.1]

theorem total_val : (totalJet e R).val t x = FrontHeat.E e (q t x) := by
  simp [totalJet,FrontHeat.E,in_val e (t:=t) (x:=x) h,Fin.sum_univ_three,
    (h t x).1,(h t x).2.2,div_eq_mul_inv,pow_two]

theorem mass_val : (massJet n R).val t x = EulerRay.mass n (q t x) := by
  simp [massJet,EulerRay.mass,NormalTrace.j,projected n (t:=t) (x:=x) h,(h t x).1]

theorem stream_val (hR : ∀ t x, 0 < R.rho.val t x) (m : Kind) :
    (streamJet n e R hR m).val t x = stream n e (q t x) m := by
  have hp := projected n (t:=t) (x:=x) h
  have hi := in_val e (t:=t) (x:=x) h
  have ht := total_val e (t:=t) (x:=x) h
  have hm := mass_val n (t:=t) (x:=x) h
  cases m <;> simp only [streamJet,stream,hp,hi,ht,hm,val_const,val_add,val_mul,val_sub,
    (h t x).1,(h t x).2.1,(h t x).2.2,EulerRay.mom,EulerRay.total,EulerRay.inside,
    FrontHeat.p,FrontHeat.flux,FrontHeat.entropyFlux,StiffPhase.s,Jump.Gas.s,
    NormalTrace.localState,logarithm,EulerRay.mass]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.projected
#print axioms Kasumi.BuriedWeak.in_val
#print axioms Kasumi.BuriedWeak.total_val
#print axioms Kasumi.BuriedWeak.mass_val
#print axioms Kasumi.BuriedWeak.stream_val
