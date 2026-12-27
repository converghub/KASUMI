import SimplexSolution

/-! Integer coordinates at one common denominator. A stored coordinate
is modeled by its signed integer numerator and a power-of-two denominator.
Any common exponent no smaller than the input exponents works. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

structure DyadicCoord where
  num : ℤ
  shift : ℕ

def decode (q : DyadicCoord) : ℝ := q.num / (2:ℝ)^q.shift
def align (q : DyadicCoord) (k : ℕ) : ℤ :=
  q.num * (((2:ℕ)^k / (2:ℕ)^q.shift : ℕ) : ℤ)

theorem common_exponent (q : DyadicCoord) {k : ℕ} (h : q.shift ≤ k) :
    (align q k : ℝ) = (2:ℝ)^k * decode q := by
  let a := (2:ℕ)^k / (2:ℕ)^q.shift
  have hn : a * (2:ℕ)^q.shift = (2:ℕ)^k := Nat.div_mul_cancel (pow_dvd_pow _ h)
  have he : (a : ℝ) * (2:ℝ)^q.shift = (2:ℝ)^k := by exact_mod_cast hn
  rw [align,Int.cast_mul,Int.cast_natCast,decode]
  change (q.num : ℝ) * (a : ℝ) = _
  rw [← he]
  field_simp
  ring

def readV (v : Vertices I DyadicCoord) (a : I) (f : Side I) := decode (v a f)
def readE (e : Edges I DyadicCoord) (a : I) (f g : Side I) := decode (e a f g)
def writeV (v : Vertices I DyadicCoord) (k : ℕ) (a : I) (f : Side I) := align (v a f) k
def writeE (e : Edges I DyadicCoord) (k : ℕ) (a : I) (f g : Side I) := align (e a f g) k
def element (v : Vertices I DyadicCoord) (e : Edges I DyadicCoord) :=
  nodalField (readV v) (readE e)
def jacInt (v : Vertices I DyadicCoord) (e : Edges I DyadicCoord) (k : ℕ) :=
  intJac (writeV v k) (writeE e k)

theorem dyadic_jac {v : Vertices I DyadicCoord} {e : Edges I DyadicCoord} {k : ℕ}
    (hv : ∀ a f, (v a f).shift ≤ k) (he : ∀ a f g, (e a f g).shift ≤ k) :
    Scaled (element v e) (jacInt v e k) ((2:ℝ)^k) :=
  scaled_jac (fun a f => common_exponent (v a f) (hv a f))
    (fun a f g => common_exponent (e a f g) (he a f g))

theorem element_shape (v : Vertices I DyadicCoord) (e : Edges I DyadicCoord) (a : I) :
    Poly 2 (element v e a) := nodal_shape _ _ a

end Kasumi.Simplex

#print axioms Kasumi.Simplex.common_exponent
#print axioms Kasumi.Simplex.dyadic_jac
#print axioms Kasumi.Simplex.element_shape
