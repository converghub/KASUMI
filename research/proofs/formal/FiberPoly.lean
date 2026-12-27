import PressureScanOptimal

/-! Exact arithmetic for univariate rational constraints. Coefficients are stored from high to low degree, and leading zeros are allowed. -/
namespace Kasumi.Fiber
open Cut Finset

abbrev Pol := List ℚ

noncomputable def E : Pol → ℝ → ℝ
  | [], _ => 0
  | a::p, x => a*x^p.length+E p x

def Q : Pol → ℚ → ℚ
  | [], _ => 0
  | a::p, x => a*x^p.length+Q p x

def scale (r : ℚ) (p : Pol) := p.map (r*·)
def shift (p : Pol) (n : ℕ) := p ++ List.replicate n (0:ℚ)

def plus : Pol → Pol → Pol
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q =>
    if q.length < p.length then a::plus p (b::q)
    else if p.length < q.length then b::plus (a::p) q
    else (a+b)::plus p q
termination_by p q => p.length+q.length

def times : Pol → Pol → Pol
  | [], _ => []
  | a::p, q => plus (scale a (shift q p.length)) (times p q)

def slope : Pol → Pol
  | [] => []
  | _::[] => []
  | a::b::q => (a*(q.length+1))::slope (b::q)

theorem Q_cast (p : Pol) (x : ℚ) : ((Q p x):ℝ)=E p x := by
  induction p with
  | nil => simp [Q,E]
  | cons a p ih => simp [Q,E,ih]

theorem scaled (a : ℚ) (p : Pol) (x : ℝ) :
    E (scale a p) x = (a:ℝ)*E p x := by
  induction p with
  | nil => simp [E,scale]
  | cons b p ih =>
    simp only [scale] at ih ⊢
    simp [E,ih]
    ring

theorem zeros (n : ℕ) (x : ℝ) : E (List.replicate n 0) x=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,E,ih]

theorem shifted (p : Pol) (n : ℕ) (x : ℝ) : E (shift p n) x=E p x*x^n := by
  induction p with
  | nil => simp [shift,zeros,E]
  | cons a p ih =>
    simp only [shift] at ih ⊢
    simp [E,ih,pow_add]
    ring

end Kasumi.Fiber
#print axioms Kasumi.Fiber.Q_cast
#print axioms Kasumi.Fiber.scaled
#print axioms Kasumi.Fiber.zeros
#print axioms Kasumi.Fiber.shifted
