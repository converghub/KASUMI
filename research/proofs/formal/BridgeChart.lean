import BridgeAssembly

/-! Planar chart (t, ξ, y, z) → (t, ξ + V t, y, z) of unit determinant. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock Set MeasureTheory

abbrev Plane := ℝ × ℝ
abbrev Point := Plane × Plane
abbrev Vector := Slot → Point → ℝ

def point (V : ℝ) (p : Point) : X := ![p.1.2 + V*p.1.1,p.2.1,p.2.2]
def timeX : Slot := some 0
def place (p : Point) : Slot → ℝ
  | none => p.1.1
  | some a => ![p.1.2,p.2.1,p.2.2] a

def vary (p : Point) (b : Slot) (s : ℝ) : Point :=
  match b with
  | none => ((s,p.1.2),p.2)
  | some a => ![((p.1.1,s),p.2),(p.1,(s,p.2.2)),(p.1,(p.2.1,s))] a

def Derives (F R : Vector) (p : Point) :=
  ∀ b, HasDerivAt (fun v => F b (vary p b v)) (R b p) (place p b)

structure Slab where
  T : ℝ
  y0 : ℝ
  y1 : ℝ
  z0 : ℝ
  z1 : ℝ
  orderedT : 0 ≤ T
  orderedY : y0 ≤ y1
  orderedZ : z0 ≤ z1

def region (B : Slab) (l r : ℝ) : Set Point :=
  (Icc 0 B.T ×ˢ Icc l r) ×ˢ (Icc B.y0 B.y1 ×ˢ Icc B.z0 B.z1)

def rect (a b c d : ℝ) : Measure Plane :=
  (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))

def box (B : Slab) (l r : ℝ) : Measure Point :=
  (rect 0 B.T l r).prod (rect B.y0 B.y1 B.z0 B.z1)

def face (B : Slab) (f : Point → ℝ) (a : ℝ) :=
  ∫ yz, (∫ t in (0:ℝ)..B.T, f ((t,a),yz)) ∂rect B.y0 B.y1 B.z0 B.z1

def rim (B : Slab) (p : Point) : Prop :=
  p.1.1 = 0 ∨ p.1.1 = B.T ∨ p.2.1 = B.y0 ∨ p.2.1 = B.y1 ∨ p.2.2 = B.z0 ∨ p.2.2 = B.z1

def transport (V : ℝ) (i : D) (m : Component) (u : Field) (b : Slot) (p : Point) :=
  let q := u p.1.1 (point V p)
  current material i b q m - (if b = timeX then V else 0) * current material i none q m

def rhs (A : ℝ) (i : D) (m : Component) (q : Q) :=
  match m with
  | .mass => 0
  | .momentum a => applied A q i a
  | .energy => power A q i
  | .entropy => ContinuumEntropy.production material q (resistance A q) (conduct q) i

structure Column (F R : Vector) (p : Point) : Prop where
  flux : ∀ b, ContinuousAt (F b) p
  rate : ∀ b, ContinuousAt (R b) p
  derivative : Derives F R p

theorem vary_self (p : Point) (b : Slot) : vary p b (place p b) = p := by
  rcases b with _|a
  · rfl
  fin_cases a <;> rfl

end Kasumi.Bridge
#print axioms Kasumi.Bridge.vary_self
