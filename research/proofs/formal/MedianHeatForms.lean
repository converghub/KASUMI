import MedianHeatMultiplicity

/-! Coefficients for the rational level test. Clearing two positive quadratic denominators gives one quartic. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
structure Square (K : Type) where
  a : K
  b : K
  c : K

structure Form (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K

def quad {K : Type} [_root_.Field K] (X : Square K) (z : K) := X.a*z^2+X.b*z+X.c
def linear {K : Type} [_root_.Field K] (X : Square K) (z : K) := 2*X.a*z+X.b

def level {K : Type} [_root_.Field K] (s q : K) (X Y : Square K) : Form K where
  a := s*X.a*Y.a
  b := s*(X.a*Y.b+X.b*Y.a)
  c := s*(X.a*Y.c+X.b*Y.b+X.c*Y.a)+q*Y.a+(1-q)*X.a
  d := s*(X.b*Y.c+X.c*Y.b)+q*Y.b+(1-q)*X.b
  e := s*X.c*Y.c+q*Y.c+(1-q)*X.c

def poly (W : Form ℝ) (z : ℝ) := quartic W.a W.b W.c W.d W.e z
def diff (W : Form ℝ) (z : ℝ) := slope4 W.a W.b W.c W.d z

theorem level_value (s q : ℝ) (X Y : Square ℝ) (z : ℝ) :
    poly (level s q X Y) z=s*quad X z*quad Y z+q*quad Y z+(1-q)*quad X z := by
  simp only [poly,level,quad,quartic]
  ring

theorem level_diff (s q : ℝ) (X Y : Square ℝ) (z : ℝ) :
    diff (level s q X Y) z=s*(linear X z*quad Y z+quad X z*linear Y z)+
      q*linear Y z+(1-q)*linear X z := by
  simp only [diff,level,slope4,quad,linear]
  ring

def firstQ {K : Type} [_root_.Field K] (c q : K) : Square K where
  a := (1-q)^2
  b := (1-q)*(2*c+q)
  c := c*(c+q)

def secondQ {K : Type} [_root_.Field K] (c q : K) : Square K where
  a := q^2
  b := -q*(2*c+q+1)
  c := (c+q)*(c+1)

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.level_value
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.level_diff
