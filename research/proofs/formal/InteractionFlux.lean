import FanFamily
import BuriedWeakStateFlux

/-! Space–time jets for mass, momentum, both energies and entropy.
    Effective pressure varies in time along expanding layers. -/
noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {J : Set ℝ} {t x : ℝ}

structure GasJet (J : Set ℝ) where
  rho : Jet J
  P : Jet J
  vel : V → Jet J

def Matches (R : GasJet J) (q : StateFunction) : Prop :=
  ∀ t x, R.rho.val t x=(q t x).ρ ∧ R.P.val t x=(q t x).p ∧ ∀ k, (R.vel k).val t x=(q t x).v k

def projection (n : Axis V) (R : GasJet J) :=
  con (n.ν 0)*R.vel 0 + con (n.ν 1)*R.vel 1 + con (n.ν 2)*R.vel 2

def inJet (e : EOS) (R : GasJet J) :=
  (R.P*con ((e.γ-1)⁻¹)+con e.pInf) + R.rho * con e.q

def totalJet (e : EOS) (R : GasJet J) :=
  inJet e R + R.rho*(R.vel 0*R.vel 0+R.vel 1*R.vel 1+R.vel 2*R.vel 2)*con ((2:ℝ)⁻¹)

def massJet (n : Axis V) (R : GasJet J) := R.rho*(projection n R - con n.D)

def streamJet (n : Axis V) (e : EOS) (R : GasJet J)
    (hR : ∀ t x, 0 < R.rho.val t x) (hP : ∀ t x, 0 < R.P.val t x) : Kind → Jet J
  | .mass => massJet n R
  | .momentum k => massJet n R * R.vel k + (R.P-con e.pInf)*con (n.ν k)
  | .energy => (projection n R-con n.D) * totalJet e R + (R.P-con e.pInf) * projection n R
  | .internal => (projection n R-con n.D) * inJet e R
  | .entropy => massJet n R * (con e.cv*(logarithm R.P hP - con e.γ*logarithm R.rho hR))

variable (n : Axis V) (e : EOS) {R : GasJet J} {q : StateFunction} (h : Matches R q)
attribute [local simp] val_const val_add val_mul val_sub
include h

theorem projected : (projection n R).val t x = NormalTrace.u n.ν (q t x) := by
  simp [projection,NormalTrace.u,Fin.sum_univ_three,(h t x).2.2]

theorem in_val : (inJet e R).val t x = FrontHeat.U e (q t x) := by
  simp [inJet,FrontHeat.U,div_eq_mul_inv,(h t x).1,(h t x).2.1]

theorem total_val : (totalJet e R).val t x = FrontHeat.E e (q t x) := by
  simp [totalJet,FrontHeat.E,in_val e (t:=t) (x:=x) h,Fin.sum_univ_three,
    (h t x).1,(h t x).2.2,div_eq_mul_inv,pow_two]

theorem mass_val : (massJet n R).val t x = EulerRay.mass n (q t x) := by
  simp [massJet,EulerRay.mass,NormalTrace.j,projected n (t:=t) (x:=x) h,(h t x).1]

theorem stream_val (hR : ∀ t x, 0 < R.rho.val t x) (hP : ∀ t x, 0 < R.P.val t x) (m : Kind) :
    (streamJet n e R hR hP m).val t x = stream n e (q t x) m := by
  have hp := projected n (t:=t) (x:=x) h
  have hi := in_val e (t:=t) (x:=x) h
  have ht := total_val e (t:=t) (x:=x) h
  have hm := mass_val n (t:=t) (x:=x) h
  cases m <;> simp only [streamJet,stream,hp,hi,ht,hm,val_const,val_add,val_mul,val_sub,
    (h t x).1,(h t x).2.1,(h t x).2.2,EulerRay.mom,EulerRay.total,EulerRay.inside,
    FrontHeat.p,FrontHeat.flux,FrontHeat.entropyFlux,StiffPhase.s,Jump.Gas.s,
    NormalTrace.localState,logarithm,EulerRay.mass]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.projected
#print axioms Kasumi.Interaction.in_val
#print axioms Kasumi.Interaction.total_val
#print axioms Kasumi.Interaction.mass_val
#print axioms Kasumi.Interaction.stream_val
