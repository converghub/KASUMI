import echo_core

noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory
open Kasumi.Bath


/-- Soft and stiff materials have different reference lengths per
unit travel time, and unit mass per unit travel time. The reference map
is given separately. These fields give motion relative to that map. -/
def inc (w : Signal) (t x : ℝ) := w.a (t-x)
def ret (w : Signal) (t x : ℝ) := echo (w.a (foot w 2 (t+x)))
def vel (w : Signal) (t x : ℝ) := velocity (inc w t x) (ret w t x)
def stress (w : Signal) (t x : ℝ) := load (inc w t x) (ret w t x)
def travel (w : Signal) (t x : ℝ) :=
  offset/2 * (primitive w (t-x) + back w (t+x)) - offset*max 0 x
def potential (w : Signal) (t x : ℝ) :=
  offset/2 * (back w (t+x) - primitive w (t-x))
def move (w : Signal) (t x : ℝ) := travel w t (min x (front w t))
def impulse (w : Signal) (t x : ℝ) := potential w t (min x (front w t))
def kineticScale : ℝ := offset^2/4
def normalE (w : Signal) (L t : ℝ) :=
  kineticScale * ((∫ s in foot w 1 t..t+L, (w.a s)^2) +
    ∫ s in t-L..t+front w t, (echo (w.a (foot w 2 s)))^2) + offset^2/6*front w t
def flux (w : Signal) (L t : ℝ) := stress w t (-L)*vel w t (-L)

theorem work_flux (w : Signal) (L t : ℝ) :
    flux w L t = kineticScale * (inc w t (-L)^2 - ret w t (-L)^2) := by
  unfold flux kineticScale stress vel velocity load
  ring

end Kasumi.Echo
end
#print axioms Kasumi.Echo.work_flux
