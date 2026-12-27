import BuriedFVIdentification

/-! Recover the primitive-variable relaxation equations from conservative rates, including the full thermal source. Designed for comparison against an arbitrary competing solution. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

open EulerRay (vel kinetic)
open PhaseDrag (force heat lap)
open PhaseAffine (dot)

def heating (q : Cell) (i : I) :=
  heat (vel q) (link q) i-lap mix (temperatureOf q) i

variable {q : ℝ → Cell} (he : SolveAt L hL q t)
include he
theorem vel_rate (i : I) (k : V) :
    HasDerivAt (fun r => col (q r) k i) (-lap (link (q t)) (col (q t) k) i/(q t i).ρ) t := by
  have hv : (fun r => col (q r) k i) =
      (fun r => momentum (q r) i k/(q r i).ρ) := by
    funext r
    exact (mul_div_cancel_left₀ _ (q r i).density.ne').symm
  rw [hv]
  convert (he.mom i k).div (he.mass i) (q t i).density.ne' using 1
  change push (q t) i k/(q t i).ρ = _
  have hp := (q t i).density
  field_simp
  ring

theorem kinetic_rate (i : I) :
    HasDerivAt (fun r => (q r i).ρ*kinetic (vel (q r) i))
      (-dot (q t i).v (force (vel (q t)) (link (q t)) i)) t := by
  have hk (k : V) : HasDerivAt
      (fun r => (q r i).ρ*(col (q r) k i)^2/2)
      (-((q t i).v k*force (vel (q t)) (link (q t)) i k)) t := by
    convert ((he.mass i).mul ((vel_rate L hL he i k).pow 2)).div_const 2 using 1
    have hp := (q t i).density
    unfold col
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,force,vel]
    field_simp
    ring
  simpa only [kinetic,vel,col,dot,sum_neg_distrib,←sum_div,←mul_sum,mul_div_assoc] using
    HasDerivAt.sum (u:=univ) (fun k _ => hk k)

theorem pressure_rate (i : I) :
    HasDerivAt (fun r => (q r i).p) (heating (q t) i) t := by
  have hp : (fun r => (q r i).p) =
      (fun r => totalE L hL (q r) i-(q r i).ρ*kinetic (vel (q r) i)-L i) := by
    funext r
    rw [energy_value]
    ring
  rw [hp]
  convert ((he.energy i).sub (kinetic_rate L hL he i)).sub_const (L i) using 1
  rw [power,heating,sameTemp]
  ring

theorem temperature_rate (i : I) :
    HasDerivAt (fun r => temperatureOf (q r) i) (heating (q t) i/(q t i).ρ) t := by
  convert (pressure_rate L hL he i).div (he.mass i) (q t i).density.ne' using 1
  have hp := (q t i).density
  field_simp
  ring

theorem local_relaxation :
    PhaseODE.At (fun i => (q t i).ρ) (fun i => (q t i).ρ)
      (fun r => vel (q r)) (fun r => temperatureOf (q r)) (link (q t)) mix t :=
  ⟨fun i => (q t i).density,fun i => (q t i).density,
    fun i => div_pos (q t i).pressure (q t i).density,drag_law _,exchange_law,
    vel_rate L hL he,temperature_rate L hL he⟩

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.vel_rate
#print axioms Kasumi.BuriedFV.kinetic_rate
#print axioms Kasumi.BuriedFV.pressure_rate
#print axioms Kasumi.BuriedFV.temperature_rate
#print axioms Kasumi.BuriedFV.local_relaxation
