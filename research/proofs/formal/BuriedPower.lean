import BuriedDegree

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {d : ℝ} {n m : ℕ} {f : ℝ → ℝ}

theorem low_xmul (hf : Low d n f) : Low d (n+1) (fun x => x*f x) := by
  have he (f : ℝ → ℝ) : diff d (fun x => x*f x) =
      fun x => x*diff d f x + (d*diff d f x + (-d)*f x) := by
    ext x
    unfold diff
    ring
  induction n generalizing f with
  | zero =>
    rw [Low,he,show diff d f = (fun _ => 0) from funext hf]
    simp only [mul_zero,zero_add]
    exact low_scale hf _
  | succ n ih =>
    rw [Low,he]
    exact low_add (ih (f:=diff d f) hf)
      (low_add (low_scale (low_succ (f:=diff d f) (n:=n) hf) _) (low_scale hf _))

theorem low_id (d : ℝ) : Low d 1 id := by
  simpa using low_xmul (low_const d 0 1)

theorem low_pow (d : ℝ) (n : ℕ) : Low d n (fun x => x^n) := by
  induction n with
  | zero => simpa using low_const d 0 1
  | succ n ih => simpa only [pow_succ',id_eq] using low_xmul ih

def pressurePoly : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1,x => x*pressurePoly n x+(x+3)

theorem low_pressure (d : ℝ) (n : ℕ) : Low d n (pressurePoly n) := by
  induction n with
  | zero => exact low_const d 0 0
  | succ n ih =>
    exact low_add (low_xmul ih)
      (low_enlarge (low_add (low_id d) (low_const _ _ 3)) (by omega : 1 ≤ n+1))

theorem pressure_identity (n : ℕ) (x : ℝ) :
    pressurePoly n x*(x-1) = (x^n-1)*(x+3) := by
  induction n with
  | zero => simp [pressurePoly]
  | succ n ih =>
    rw [pressurePoly,pow_succ]
    linear_combination x*ih

theorem low_affine (d : ℝ) (a b : ℝ) : Low d 1 (fun x => a*x+b) :=
  low_add (low_scale (low_id d) a) (low_const _ _ _)

end Kasumi.Buried
#print axioms Kasumi.Buried.low_xmul
#print axioms Kasumi.Buried.low_id
#print axioms Kasumi.Buried.low_pow
#print axioms Kasumi.Buried.low_pressure
#print axioms Kasumi.Buried.pressure_identity
#print axioms Kasumi.Buried.low_affine
