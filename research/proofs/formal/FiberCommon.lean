import FiberAdd

/-! Each cancellation removes a leading term without changing the common real zeros. No factorisation or root oracle is needed. -/
namespace Kasumi.Fiber
open Cut Finset

def trim : Pol → Pol
  | [] => []
  | a::p => if a=0 then trim p else a::p

theorem trimmed (p : Pol) (x : ℝ) : E (trim p) x=E p x := by
  induction p with
  | nil => rfl
  | cons a p ih => by_cases ha : a=0 <;> simp [trim,ha,E,ih]

theorem trim_len (p : Pol) : (trim p).length ≤ p.length := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [trim]
    split
    · simp only [List.length_cons]; omega
    exact le_rfl

theorem head_ne {p q : Pol} {a : ℚ} (h : trim p=a::q) : a≠0 := by
  induction p with
  | nil => contradiction
  | cons b p ih =>
    rw [trim] at h
    split at h
    · exact ih h
    rename_i hn
    cases h
    exact hn

def cancel (a : ℚ) (p : Pol) (b : ℚ) (q : Pol) :=
  plus p (scale (-a/b) (shift q (p.length-q.length)))

theorem cancel_length {a b : ℚ} {p q : Pol} (h : q.length ≤ p.length) :
    (cancel a p b q).length = p.length := by
  simp only [cancel,plus_length,scale,shift,List.length_map,List.length_append,List.length_replicate]
  omega

def common : Pol → Pol → Pol
  | [], q => trim q
  | a::p, [] => trim (a::p)
  | a::p, b::q =>
    if a=0 then common p (b::q)
    else if b=0 then common (a::p) q
    else if q.length ≤ p.length then common (cancel a p b q) (b::q)
    else common (a::p) (cancel b q a p)
termination_by p q => p.length + q.length
decreasing_by
  all_goals simp only [List.length_cons]
  · omega
  · omega
  · rw [cancel_length (by omega)]; omega
  rw [cancel_length (by omega)]; omega

variable {a b : ℚ} {p q : Pol} (x : ℝ)

theorem cancel_at (hb : b ≠ 0) (h : q.length ≤ p.length) :
    E (cancel a p b q) x = E (a::p) x-E (b::q) x*((a:ℝ)/b*x^(p.length-q.length)) := by
  have hpow : x^p.length=x^q.length*x^(p.length-q.length) := by rw [←pow_add,Nat.add_sub_of_le h]
  rw [cancel,added,scaled,shifted,E,E,hpow]
  push_cast
  have : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  field_simp
  ring

end Kasumi.Fiber
#print axioms Kasumi.Fiber.trimmed
#print axioms Kasumi.Fiber.trim_len
#print axioms Kasumi.Fiber.head_ne
#print axioms Kasumi.Fiber.cancel_length
#print axioms Kasumi.Fiber.cancel_at
