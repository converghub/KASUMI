import TransferRatio

/-! Positive two-register transfer. All powers in its energy denominator have nonnegative coefficients. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}

def state {R : Type} [Semiring R] (b d : R) : ℕ → R × R
  | 0 => (0,1)
  | n+1 =>
    let (s,h) := state b d n
    let u := d*s+h
    (u,d*h+b*u)

def result {R : Type} [Semiring R] (t : R) (N : ℕ) := (t+4)*(state t 1 N).1

theorem closed_state (hr : t*r=(1-r)^2) (N : ℕ) :
    (state t 1 N).1*r^N*(1-r^2)=r*(1-(r^N)^2) ∧
    (state t 1 N).2*r^N*(1+r)=1+r*(r^N)^2 := by
  induction N with
  | zero => simp [state]
  | succ n ih =>
    have hf : ((state t 1 n).1+(state t 1 n).2)*r^n*(1-r^2)=1-((r^n)*r)^2 := by
      linear_combination ih.1 + (1-r)*ih.2
    rw [state,pow_succ]
    dsimp only
    rw [one_mul,one_mul]
    constructor
    · linear_combination r*hf
    linear_combination r*ih.2 + (1-r)*hf +
      ((state t 1 n).1+(state t 1 n).2)*r^n*(1+r)*hr

theorem identity (ha : a.lo<a.hi) (N : ℕ) :
    base a*result (base a/depthOf a) N*(root a)^N=
      scale a*(1-(root a^N)^2) := by
  have hr := (closed_state (ratio ha) N).1
  apply mul_left_cancel₀ (sub_pos.mpr
    (pow_lt_one₀ (root_range a).1 (root_range a).2 (by decide : (2:ℕ)≠0))).ne'
  rw [result]
  linear_combination base a*(base a/depthOf a+4)*hr + (1-(root a^N)^2)*factor ha

theorem transform (ha : a.lo<a.hi) (N : ℕ) :
    splitRate a N=4*N/(base a*result (base a/depthOf a) N) := by
  rw [splitRate,←identity ha]
  exact mul_div_mul_right _ _ (pow_pos (root_pos a ha) N).ne'

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.closed_state
#print axioms Kasumi.Buried.Moment.Higher.Transfer.identity
#print axioms Kasumi.Buried.Moment.Higher.Transfer.transform
