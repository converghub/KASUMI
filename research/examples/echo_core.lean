import bath_input
import bath_positive

noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory
open Kasumi.Bath


/-- Incoming longitudinal invariant divided by the stress offset.
Coordinates measure travel time on the compressed branch. -/
structure Signal where
  a : ℝ → ℝ
  cont : Continuous a
  range : ∀ s, a s ∈ Icc (2:ℝ) 4

def primitive (w : Signal) (s : ℝ) := ∫ r in (0:ℝ)..s, w.a r
def clock (w : Signal) (n s : ℝ) := s + n * primitive w s
def foot (w : Signal) (n : ℝ) := Function.invFun (clock w n)
def front (w : Signal) (t : ℝ) := primitive w (foot w 1 t)
def back (w : Signal) (t : ℝ) := primitive w (foot w 2 t)

def offset : ℝ := 1/8
def ratio (a : ℝ) := a/(1+a)
def echo (a : ℝ) := a/(1+2*a)
def velocity (a b : ℝ) := offset*(a+b)/2
def load (a b : ℝ) := offset*(a-b)/2
def squeeze (a : ℝ) := offset + load a (echo a)
def generation (a : ℝ) := offset/2 * a * (squeeze a - 4*offset/3)
def shock (w : Signal) (t : ℝ) := ∫ r in (0:ℝ)..foot w 1 t, generation (w.a r)

theorem incoming_identity (a b : ℝ) :
    velocity a b + load a b = offset*a ∧ velocity a b - load a b = offset*b := by
  unfold velocity load
  constructor <;> ring

end Kasumi.Echo
end
#print axioms Kasumi.Echo.incoming_identity
