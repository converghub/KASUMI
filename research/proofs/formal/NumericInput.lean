import Mathlib.Data.Rat.Cast.Defs

/-! Strict signed integer or integer fraction. Do not interpret an absent numerator as a zero reading. -/
namespace Kasumi.NumericInput

def nat? (s : String) : Option ℕ :=
  if s.isEmpty || !(s.toList.all Char.isDigit) then none else s.toNat?

def int? (s : String) : Option ℤ :=
  match s.toList with
  | '-'::t => (nat? (String.mk t)).map (fun v => -(v:ℤ))
  | _ => (nat? s).map Int.ofNat

def token (w : List String) : Option ℚ := do
  match w with
  | [n] => return (← int? n)
  | [n,d] =>
    let v ← nat? d
    if v=0 then none else return (← int? n)/(v:ℚ)
  | _ => none

def rational (s : String) := token (s.splitOn "/")

theorem blank : nat? ""=none := by decide
theorem missing : int? "-"=none := by decide
theorem solitary : token ["-"]=none := by simp [token,missing]
theorem fraction (d : String) : token ["",d]=none := by
  have h : int? ""=none := by decide
  cases hh : nat? d with
  | none => simp [token,hh]
  | some v => by_cases hv : v=0 <;> simp [token,hh,hv,h]

theorem sign_only (d : String) : token ["-",d]=none := by
  cases hh : nat? d with
  | none => simp [token,hh]
  | some v => by_cases hv : v=0 <;> simp [token,hh,hv,missing]

theorem no_zero_divisor (n d : String) (h : nat? d=some 0) : token [n,d]=none := by
  simp [token,h]

end Kasumi.NumericInput
#print axioms Kasumi.NumericInput.blank
#print axioms Kasumi.NumericInput.missing
#print axioms Kasumi.NumericInput.solitary
#print axioms Kasumi.NumericInput.fraction
#print axioms Kasumi.NumericInput.sign_only
#print axioms Kasumi.NumericInput.no_zero_divisor
