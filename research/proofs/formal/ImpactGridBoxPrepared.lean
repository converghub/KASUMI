import ImpactGridBox

/-!
The six factors and any number of forward probes share two exponentials
and one paired binary power. The retained preparation includes the
symbolic damping coefficient, even when the direct box ends at zero.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

structure Prepared where
  factors : Factors
  damping : Factored
  response : Box
  measure : ℚ
  midpoint : ℚ
  deriving DecidableEq

def assemble (p : ℕ) (T : ℚ) (d : Grid) (ht : 0 < T) : Prepared :=
  let h := step T d
  let b := implicitBase h
  let r := retained h
  let gap := correction p d.j h
  let z := powers p (2*d.n) (add (point b) gap) (point b)
  let e := expAt p (-2*T)
  let release := restrict (2*T/(1+2*T)) (min 1 (2*T)) (sub (point 1) e)
  let cut := gridCut p T d ht
  let be := restrict r 1 (sub (point 1) z.right)
  let loss := if d.j = 0 then point 0 else restrict (r*b) 1 (sub (point 1) z.left)
  let exact := quotient be release
  let gain := quotient loss release
  let floor := minimumRate T d
  let speed := restrict (max floor (h/2*cut.lo)) (min h 1) (sub exact cut)
  let slope := max ((2*d.n:ℚ)*e.lo) z.slope.lo
  let drag : Box := ⟨-(gap.hi*z.slope.hi/release.lo),-(gap.lo*slope/release.hi)⟩
  let net := sub gain cut
  let checked := if 2 ≤ d.j then (⟨max floor net.lo,net.hi⟩ : Box) else net
  let coefficient := quotient ⟨slope,z.slope.hi⟩ release
  let damping : Factored := ⟨r,d.j+1,coefficient⟩
  ⟨⟨cut,exact,gain,speed,drag,checked⟩,damping,sub loss (mul cut release),
    T/(12*(d.m:ℚ)^2),(T+h)/2⟩

def prepare (p : ℕ) (T : ℚ) (d : Grid) : Option Prepared :=
  if ht : 0 < T ∧ T ≤ 100 then some (assemble p T d ht.1) else none

def Prepared.forward (a : Prepared) (U C ν k : ℚ) :=
  sub (mul (point U) a.response) (point (C*a.measure*(2*ν-k*a.midpoint)))

def pairRun (p : ℕ) (T U C ν k : ℚ) (d : Grid) : Option (Factors × Box) :=
  (prepare p T d).map fun a => (a.factors, a.forward U C ν k)

theorem assemble_factors (p : ℕ) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    (assemble p T d ht).factors = weights p T d ht := by
  have hh := step_pos ht d
  have hg := (correction_bounds p d.j hh).1
  have hs := (secant_positive p ht hu d).le
  have he := ordered (correction_holds p d.j hh)
  have hf := ordered (secant_holds p ht hu d)
  rw [weights,drop_quotient p ht hu d,dropSize,mul_ends hg hs he hf]
  rfl

theorem assemble_damping (p : ℕ) (ht : 0 < T) (d : Grid) :
    (assemble p T d ht).damping = factoredDamping p T d := rfl

theorem assemble_forward (p : ℕ) (ht : 0 < T) (d : Grid) (U C ν k : ℚ) :
    (assemble p T d ht).forward U C ν k = total p T U C ν k d ht := by
  have hs : C*(T/(12*(d.m:ℚ)^2))*(2*ν-k*((T+step T d)/2)) = drainSum T C ν k d := by
    unfold drainSum
    ring
  rw [total,←hs]
  rfl

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.assemble_factors
#print axioms Kasumi.Impact.Port.GridBox.assemble_damping
#print axioms Kasumi.Impact.Port.GridBox.assemble_forward
