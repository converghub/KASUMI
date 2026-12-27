import SimplexNodal
import SimplexFlux

/-! Dyadic inputs and exact graph rates. A permutation sends the last
reference vertex to the vertex opposite the desired face. All exported
velocities are read on a second integer grid, independently of the
coordinate exponent. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} {d : ℕ}

structure SpeedData (Q : Samples C d) (i : C) where
  v : Vertices (Fin d) DyadicCoord
  e : Edges (Fin d) DyadicCoord
  exponent : ℕ
  boundedV : ∀ a f, (v a f).shift ≤ exponent
  boundedE : ∀ a f g, (e a f g).shift ≤ exponent
  exactV : readV v = Q.speed i
  exactE : readE e = Q.midSpeed i

def speedInts {Q : Samples C d} {i : C} (U : SpeedData Q i) :=
  nodalInts (writeV U.v U.exponent) (writeE U.e U.exponent)

def rateDen (d k l : ℕ) := Nat.factorial (2*d) * ((2:ℕ)^k)^(d-1) * (2:ℕ)^l

theorem inside_knot (f : Side I) : Inside (knot f) := by
  have h (g : Side I) : 0 ≤ bary g (knot f) := by rw [bary_knot]; split <;> norm_num
  exact ⟨fun i => h (some i),h none⟩

theorem signed_cast {h : Word (Fin d) → ℤ} {σ l u : ℤ} (ho : Oriented h σ l u) :
    (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by rcases ho.unit with e|e <;> simp [e]

theorem speed_trace {Q : Samples C d} {i : C} (U : SpeedData Q i) (a : Fin d) (x : Pt (Fin d)) :
    integerTrace id (speedInts U) a x = (2:ℝ)^U.exponent * predictor Q i a x := by
  rw [predictor,← U.exactV,← U.exactE]
  exact nodal_trace (fun j f => common_exponent (U.v j f) (U.boundedV j f))
    (fun j f g => common_exponent (U.e j f g) (U.boundedE j f g)) a x

theorem rate_denominator (d k l : ℕ) : 0 < (rateDen d k l : ℝ) := by
  exact_mod_cast (show 0 < rateDen d k l from
    mul_pos (mul_pos (Nat.factorial_pos _) (by positivity)) (by positivity))

theorem denominator_cast (d k l : ℕ) :
    (rateDen d k l : ℝ) = fact (2*d) * (((2:ℝ)^k)^(d-1) * (2:ℝ)^l) := by
  simp [rateDen,fact,mul_assoc]

theorem dyadic_rate2 {Q : Samples C 2} (h : Checked Q mixed2) (i : C) (U : SpeedData Q i)
    (e : Labels Plane) :
    side2 (localInt (cornerData Q i) e) ≠ 0 ∧
    rawRates (makeGrid Q adj2 det2) planeRule4 (i,e (some 1)) =
      (units2 (cornerData Q i) e id (speedInts U) : ℝ) / rateDen 2 (Q.exponent i) U.exponent := by
  have hF := domain_quadratic Q i
  have hJ := exact_corners h i
  have hs : 0 < (2:ℝ)^Q.exponent i := by positivity
  have hσ := signed_cast (h.orientation i)
  have hp := (orientation2 hF hs hJ (h.orientation i) (inside_knot (e none))).1
  constructor
  · have hn := mul_ne_zero (pow_ne_zero 2 hs.ne') (sense2 hF e hσ hp).1
    rw [← side2_scaled hJ hF] at hn
    exact_mod_cast hn
  · rw [flux2 planeRule4 (by decide) e hF hσ hp hs hJ _ _ (speed_trace U)]
    symm
    apply (div_eq_iff (rate_denominator _ _ _).ne').mpr
    rw [denominator_cast,mul_comm _ (fact _ * _)]
    simp only [show (2 : ℕ) - 1 = 1 from rfl,pow_one]
    rfl

theorem dyadic_rate3 {Q : Samples C 3} (h : Checked Q mixed3) (i : C) (U : SpeedData Q i)
    (e : Labels Space) :
    side3 (localInt (cornerData Q i) e) ≠ 0 ∧
    rawRates (makeGrid Q adj3 det3) spaceRule5 (i,e (some 2)) =
      (units3 (cornerData Q i) e id (speedInts U) : ℝ) / rateDen 3 (Q.exponent i) U.exponent := by
  have hF := domain_quadratic Q i
  have hJ := exact_corners h i
  have hs : 0 < (2:ℝ)^Q.exponent i := by positivity
  have hσ := signed_cast (h.orientation i)
  have hp := (orientation3 hF hs hJ (h.orientation i) (inside_knot (e none))).1
  constructor
  · have hn := mul_ne_zero (pow_ne_zero 3 hs.ne') (sense3 hF e hσ hp).1
    rw [← side3_scaled hJ hF] at hn
    exact_mod_cast hn
  · rw [flux3 spaceRule5 (by decide) e hF hσ hp hs hJ _ _ (speed_trace U)]
    symm
    apply (div_eq_iff (rate_denominator _ _ _).ne').mpr
    rw [denominator_cast,mul_comm _ (fact _ * _)]
    rfl

end Kasumi.Simplex

#print axioms Kasumi.Simplex.inside_knot
#print axioms Kasumi.Simplex.signed_cast
#print axioms Kasumi.Simplex.speed_trace
#print axioms Kasumi.Simplex.rate_denominator
#print axioms Kasumi.Simplex.denominator_cast
#print axioms Kasumi.Simplex.dyadic_rate2
#print axioms Kasumi.Simplex.dyadic_rate3
