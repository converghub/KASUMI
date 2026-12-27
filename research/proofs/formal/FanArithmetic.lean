import FanLog

/-! The finite-volume contribution requires rational arithmetic only, even when the continuous temperature contrast contains a nontrivial exponential. The user can request any fixed number of Picard iterations or implicit solution. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open Buried (Train)
open BuriedFV (Components Within QTerms asTerms qSteps)
open PressureScan (Data On T readQ course Accepted realRow)
variable {a : Range} (o : Data) (steps : List ℚ) (η : ℚ)
variable (α Λ : ℚ) (m : Option ℕ)

def qLoad := 3*(1+o.hi)
def qReserve := 10+16*(1+o.hi*(o.hi+3)/(2*(o.lo-1)^2))
def qMean :=
  let v := qLoad o
  (2+4*T o+v/2+1/6+α^2*v^3/6)/(v+1)+(v*qReserve o+1)/(2*(v+1))/2+1/24
def qMultiplier := 16*((qLoad o+1)/2)*qMean o α
def qThin (t : ℚ) := (max (1/2) (1+t))⁻¹
def qIterate (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => 1-x*qIterate x n
def qAttenuation (x : ℚ) : Option ℕ → ℚ
  | none => 1/(1+x)
  | some n => qIterate x n
def qProduct (m : Option ℕ) : ℚ → List ℚ → ℚ
  | _,[] => 1
  | t,h::H => qAttenuation (h*qThin (t+h)) m*qProduct m (t+h) H
def constantPolicy (m : Option ℕ) : Policy := fun _ _ => m
def grid := steps.map (fun t : ℚ => (t:ℝ))

theorem qLoad_cast (h : On o a) : (qLoad o:ℝ)=load a := by
  simp [qLoad,h.2,load,Buried.guard];ring

theorem qReserve_cast (h : On o a) : (qReserve o:ℝ)=reserve a := by
  simp [qReserve,h.1,h.2,reserve,ceiling]

theorem qMean_cast (h : On o a) : (qMean o α:ℝ)=initialMean a α := by
  simp [qMean,qLoad_cast o h,qReserve_cast o h,PressureScan.window_exact o h,
    initialMean,startMean,startGap,BuriedFV.cold]

theorem qMultiplier_cast (h : On o a) : (qMultiplier o α:ℝ)=multiplier a α := by
  simp [qMultiplier,qLoad_cast o h,qMean_cast o α h,multiplier,BuriedFV.density]

theorem qThin_cast (t : ℚ) : (qThin t : ℝ)=thin t := by
  simp [qThin,thin]

theorem qIterate_cast (x : ℚ) (n : ℕ) : (qIterate x n : ℝ)=iterate x n := by
  induction n with
  | zero => simp [qIterate,iterate]
  | succ n ih => simp [qIterate,iterate,ih]

theorem qAttenuation_cast (x : ℚ) :
    (qAttenuation x m : ℝ)=attenuation x m := by
  cases m <;> simp [qAttenuation,attenuation,qIterate_cast]

theorem qProduct_cast (t : ℚ) :
    (qProduct m t steps:ℝ)=product (constantPolicy m) meanScale t (grid steps) := by
  induction steps generalizing t with
  | nil => simp [qProduct,product,grid]
  | cons δ H ih =>
    rw [qProduct,show grid (δ::H)=(δ:ℝ)::grid H from rfl,product,Rat.cast_mul,
      qAttenuation_cast,Rat.cast_mul,qThin_cast,ih,Rat.cast_add]
    rfl

theorem grid_sum : (steps.sum:ℝ)=(grid steps).sum :=
  BuriedFV.qSteps_sum (⟨0,0,steps,0⟩)

end Kasumi.Fan
#print axioms Kasumi.Fan.qLoad_cast
#print axioms Kasumi.Fan.qReserve_cast
#print axioms Kasumi.Fan.qMean_cast
#print axioms Kasumi.Fan.qMultiplier_cast
#print axioms Kasumi.Fan.qThin_cast
#print axioms Kasumi.Fan.qIterate_cast
#print axioms Kasumi.Fan.qAttenuation_cast
#print axioms Kasumi.Fan.qProduct_cast
#print axioms Kasumi.Fan.grid_sum
