import shear_integral

/-! Each material layer has unit transit time and impedance two.
Even indices travel right and odd indices travel left. Each directed
coordinate runs from the entrance 0 to the exit 1. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane

abbrev Idx := Fin 6
abbrev Values := Idx → ℝ
abbrev Profile := Idx → ℝ → ℝ
abbrev Flow := Idx → Field
abbrev slab := Icc (0:ℝ) 1

def flipRay : Idx → Idx := ![1,0,3,2,5,4]
def turn (b a c : ℝ) := (1-b)*a+b*c
def scatter (b : ℝ) (x : Values) : Values :=
  ![x 1,turn (1/2) (x 0) (x 3),turn (1/2) (x 3) (x 0),
    turn b (x 2) (x 5),turn b (x 5) (x 2),x 4]

def trace (u : Flow) (t : ℝ) : Values := fun i => u i t 1
def source (k : ℝ → ℝ) (u : Flow) (i : Idx) (t x : ℝ) :=
  k t * (u (flipRay i) t (1-x)-u i t x)

def speed (a c : ℝ) := (a+c)/2
def shear (a c : ℝ) := c-a
def dragPower (x : Values) := (x 0-x 3)^2/4
def slipPower (b : ℝ) (x : Values) := b*(1-b)*(x 2-x 5)^2
def bulk (k : ℝ → ℝ) (u : Flow) (i : Idx) (t x : ℝ) :=
  k t * (u i t x-u (flipRay i) t (1-x))^2

def mass (u : Flow) (t : ℝ) := ∑ i, ∫ x in (0:ℝ)..1, u i t x
def storeE (u : Flow) (t : ℝ) := ∑ i, ∫ x in (0:ℝ)..1, (u i t x)^2/2
def dragH (u : Flow) (t : ℝ) := ∫ r in (0:ℝ)..t, dragPower (trace u r)
def slipH (b : ℝ) (u : Flow) (t : ℝ) := ∫ r in (0:ℝ)..t, slipPower b (trace u r)
def fluidH (k : ℝ → ℝ) (u : Flow) (t : ℝ) :=
  volumeWork 0 1 t (bulk k u 0) + volumeWork 0 1 t (bulk k u 2)
def solidH (k : ℝ → ℝ) (u : Flow) (t : ℝ) := volumeWork 0 1 t (bulk k u 4)

def Along (v F : Field) := ∀ s ∈ slab, ∀ x ∈ slab, ∀ h ∈ slab, s+h ≤ 1 → x+h ≤ 1 →
  v (s+h) (x+h) - v s x = ∫ r in (0:ℝ)..h, F (s+r) (x+r)

structure Transport (b : ℝ) (k : ℝ → ℝ) (u : Flow) : Prop where
  cont : ∀ i, Box 0 1 1 (u i)
  rate : ContinuousOn k slab
  boundary : ∀ t ∈ slab, ∀ i, u i t 0 = scatter b (trace u t) i
  along : ∀ i, Along (u i) (source k u i)

theorem flip_twice (i : Idx) : flipRay (flipRay i) = i := by fin_cases i <;> rfl

end Kasumi.Bath
end
#print axioms Kasumi.Bath.flip_twice
