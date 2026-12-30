import ImpactSurdRow

/-! Exact slack and weighted derivatives at a point in one quadratic field.
One positive denominator E covers both the point and the three multipliers. -/
namespace Kasumi.Impact.Envelope.Surd
open Radical

structure Witness (n : ℕ) where
  d : ℕ
  E : ℤ
  u : Pair
  P : Pair
  T : Pair
  i : Quadratic.Side (Fin n)
  j : Quadratic.Side (Fin n)
  k : Quadratic.Side (Fin n)
  a : Pair
  b : Pair
  c : Pair

variable {n : ℕ}

noncomputable def energy (w : Witness n) : ℝ := lift w.d w.u / w.E
noncomputable def quote (w : Witness n) : Quote := (lift w.d w.P / w.E, lift w.d w.T / w.E)
noncomputable def weights (w : Witness n) : Quadratic.Weights (Quadratic.Side (Fin n)) :=
  ⟨w.i, w.j, w.k, lift w.d w.a / w.E, lift w.d w.b / w.E, lift w.d w.c / w.E⟩

def scale (m : ℤ) (x : Pair) : Pair := ⟨m*x.a, m*x.b⟩

def slack (w : Witness n) (v : Coeffs) : Pair :=
  let lin := add (add (scale v.d w.u) (scale v.a w.P)) (scale v.b w.T)
  let sq := add (mul w.d w.P w.P) (mul w.d w.T w.T)
  sub (add (whole (v.e*w.E*w.E)) (scale (2*w.E) lin)) (scale v.k sq)

def dx (w : Witness n) (v : Coeffs) : Pair := sub (whole (v.a*w.E)) (scale v.k w.P)
def dy (w : Witness n) (v : Coeffs) : Pair := sub (whole (v.b*w.E)) (scale v.k w.T)
def du (w : Witness n) (v : Coeffs) : Pair := whole (v.d*w.E)

def moment (w : Witness n) (V : Quadratic.Side (Fin n) → Coeffs) (f : Coeffs → Pair) : Pair :=
  add (add (mul w.d w.a (f (V w.i))) (mul w.d w.b (f (V w.j)))) (mul w.d w.c (f (V w.k)))

theorem lift_scale (d : ℕ) (m : ℤ) (x : Pair) : lift d (scale m x) = m * lift d x := by
  simp only [lift, scale, Int.cast_mul]
  ring

variable {D : ℤ} {v : Coeffs} {z : Quadratic.Row} {w : Witness n}

theorem lift_slack (hE : 0 < w.E) (h : Encodes D v z) :
    lift w.d (slack w v) = 2 * (D : ℝ)^3 * (w.E : ℝ)^2 *
      Quadratic.eval z (energy w) (quote w) := by
  have he : 0 < (w.E : ℝ) := Int.cast_pos.mpr hE
  simp only [slack, lift_sub, lift_add, lift_whole, lift_scale, lift_mul,
    Int.cast_mul, Int.cast_ofNat, h.e, h.d, h.a, h.b, h.k, Quadratic.eval, Quadratic.normSq,
    energy, quote]
  field_simp
  ring

theorem lift_dx (hE : 0 < w.E) (h : Encodes D v z) :
    lift w.d (dx w v) = (D : ℝ)^3 * w.E * Quadratic.gx z (quote w) := by
  have he : 0 < (w.E : ℝ) := Int.cast_pos.mpr hE
  rw [dx, lift_sub, lift_whole, Int.cast_mul, lift_scale, h.a, h.k]
  simp only [Quadratic.gx, quote]
  field_simp
  ring

theorem lift_dy (hE : 0 < w.E) (h : Encodes D v z) :
    lift w.d (dy w v) = (D : ℝ)^3 * w.E * Quadratic.gy z (quote w) := by
  have he : 0 < (w.E : ℝ) := Int.cast_pos.mpr hE
  rw [dy, lift_sub, lift_whole, Int.cast_mul, lift_scale, h.b, h.k]
  simp only [Quadratic.gy, quote]
  field_simp
  ring

theorem lift_du (w : Witness n) (h : Encodes D v z) :
    lift w.d (du w v) = (D : ℝ)^3 * w.E * z.d := by
  rw [du, lift_whole, Int.cast_mul, h.d]
  ring

variable {V : Quadratic.Side (Fin n) → Coeffs} {Z : Quadratic.Side (Fin n) → Quadratic.Row}

theorem lift_moment (hE : 0 < w.E) (h : ∀ i, Encodes D (V i) (Z i))
    (f : Coeffs → Pair) (g : Quadratic.Row → ℝ)
    (hf : ∀ {v z}, Encodes D v z → lift w.d (f v) = (D : ℝ)^3 * w.E * g z) :
    lift w.d (moment w V f) = (D : ℝ)^3 * (w.E : ℝ)^2 *
      ((weights w).a * g (Z (weights w).i) + (weights w).b * g (Z (weights w).j) +
        (weights w).c * g (Z (weights w).k)) := by
  have he : 0 < (w.E : ℝ) := Int.cast_pos.mpr hE
  simp only [moment, lift_add, lift_mul, weights, hf (h _)]
  field_simp
  ring

end Kasumi.Impact.Envelope.Surd
#print axioms Kasumi.Impact.Envelope.Surd.lift_scale
#print axioms Kasumi.Impact.Envelope.Surd.lift_slack
#print axioms Kasumi.Impact.Envelope.Surd.lift_dx
#print axioms Kasumi.Impact.Envelope.Surd.lift_dy
#print axioms Kasumi.Impact.Envelope.Surd.lift_du
#print axioms Kasumi.Impact.Envelope.Surd.lift_moment
