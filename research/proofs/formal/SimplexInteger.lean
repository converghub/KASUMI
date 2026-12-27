import SimplexOrbit

/-! An exact integer model of the common-denominator corner calculation.
The input hypothesis is only the common scaling of the stored coordinates.
All barycentric values and gradients at corners are integers. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Corners (I K : Type) := Side I → I → I → K
abbrev Vertices (I K : Type) := I → Side I → K
abbrev Edges (I K : Type) := I → Side I → Side I → K

def cornerJac (F : Field I) (v : Side I) (a i : I) := jac F a i (knot v)
def vertexInt (f g : Side I) : ℤ := if f = g then 1 else 0

def gradInt (f : Side I) (i : I) : ℤ :=
  match f with
  | none => -1
  | some j => if j = i then 1 else 0

def intJac (V : Vertices I ℤ) (E : Edges I ℤ) (z : Side I) (a i : I) : ℤ :=
  (∑ f, V a f * ((4 * vertexInt f z - 1) * gradInt f i)) +
  ∑ f, ∑ g, E a f g * (4 * (vertexInt f z * gradInt g i + vertexInt g z * gradInt f i))

def Scaled (F : Field I) (J : Corners I ℤ) (s : ℝ) :=
  ∀ z a i, (J z a i : ℝ) = s * cornerJac F z a i

theorem vertexInt_cast (f z : Side I) : (vertexInt f z : ℝ) = bary f (knot z) := by
  rw [bary_knot,vertexInt]
  split <;> simp

omit [Fintype I] in
theorem gradInt_cast (f : Side I) (i : I) : (gradInt f i : ℝ) = baryGrad f i := by
  cases f with
  | none => simp [gradInt,baryGrad]
  | some j => by_cases h : j = i <;> simp [gradInt,baryGrad,h]

theorem scaled_jac {v : Vertices I ℝ} {e : Edges I ℝ} {V : Vertices I ℤ} {E : Edges I ℤ}
    {s : ℝ} (hv : ∀ a f, (V a f : ℝ) = s*v a f) (he : ∀ a f g, (E a f g : ℝ) = s*e a f g) :
    Scaled (nodalField v e) (intJac V E) s := by
  intro z a i
  rw [cornerJac,jac,nodalField,nodal_derivative]
  unfold intJac
  simp only [Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,
    Int.cast_one,gradInt_cast,vertexInt_cast,hv,he,mul_assoc,mul_add,mul_sum]

def mixed2 {K : Type} [CommRing K] (J : Corners Plane K) (w : Word Plane) :=
  J (w 0) 0 0 * J (w 1) 1 1 - J (w 0) 1 0 * J (w 1) 0 1

def mixed3 {K : Type} [CommRing K] (J : Corners Space K) (w : Word Space) :=
  J (w 0) 0 0 * (J (w 1) 1 1 * J (w 2) 2 2 - J (w 1) 2 1 * J (w 2) 1 2) +
  J (w 0) 1 0 * (J (w 1) 2 1 * J (w 2) 0 2 - J (w 1) 0 1 * J (w 2) 2 2) +
  J (w 0) 2 0 * (J (w 1) 0 1 * J (w 2) 1 2 - J (w 1) 1 1 * J (w 2) 0 2)

theorem mixed2_cast {F : Field Plane} {J : Corners Plane ℤ} {s : ℝ}
    (hs : Scaled F J s) (w : Word Plane) :
    ((mixed2 J w : ℤ) : ℝ) = s^2 * mixed2 (cornerJac F) w := by
  unfold Scaled at hs
  simp only [mixed2,Int.cast_sub,Int.cast_mul,hs]
  ring

theorem mixed3_cast {F : Field Space} {J : Corners Space ℤ} {s : ℝ}
    (hs : Scaled F J s) (w : Word Space) :
    ((mixed3 J w : ℤ) : ℝ) = s^3 * mixed3 (cornerJac F) w := by
  unfold Scaled at hs
  simp only [mixed3,Int.cast_add,Int.cast_sub,Int.cast_mul,hs]
  ring

end Kasumi.Simplex

#print axioms Kasumi.Simplex.vertexInt_cast
#print axioms Kasumi.Simplex.gradInt_cast
#print axioms Kasumi.Simplex.scaled_jac
#print axioms Kasumi.Simplex.mixed2_cast
#print axioms Kasumi.Simplex.mixed3_cast
