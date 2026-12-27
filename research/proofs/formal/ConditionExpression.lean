import ConditionAnyHistory

/-! Arbitrary finite polynomial expressions in calibrated physical readings. Every leaf can have a different origin, degree and sampling time. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV
open Buried.Moment Buried.Moment.Higher

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

inductive ReadExpr where
  | scalar (value : ℚ)
  | moment (degree : ℕ) (origin time : ℚ)
  | add (left right : ReadExpr)
  | mul (left right : ReadExpr)
  deriving Repr

def availableAt (T : ℚ) : ReadExpr → Bool
  | .scalar _ => true
  | .moment _ _ t => decide (0≤t ∧ t≤T)
  | .add s t => availableAt T s && availableAt T t
  | .mul s t => availableAt T s && availableAt T t

def needs : ReadExpr → ℕ
  | .scalar _ => 0
  | .moment k _ _ => k
  | .add s t => max (needs s) (needs t)
  | .mul s t => max (needs s) (needs t)

def formula (arr : Array Pol) (N : ℕ) : ReadExpr → Pol
  | .scalar q => [q]
  | .moment k o _ => scale ((-1:ℚ)^N) (poly arr N k o)
  | .add s t => plus (formula arr N s) (formula arr N t)
  | .mul s t => times (formula arr N s) (formula arr N t)

noncomputable def readExpr (A : Train a) : ReadExpr → ℝ
  | .scalar q => q
  | .moment k o t => instrument D g y₀ α (Higher.power 0 k o) A t
  | .add s t => readExpr A s+readExpr A t
  | .mul s t => readExpr A s*readExpr A t

theorem raw_moment (A : Train a) (k : ℕ) (p t : ℚ) (ht : 0≤t) :
    instrument D g y₀ α (Higher.power 0 k p) A t =
      testSum A.points (fun x => (x-(p:ℝ))^k) := by
  let F : Unit → Jet := fun _ => Higher.power 0 k p
  let τ : Unit → ℝ := fun _ => t
  have hh : ∀ i, 0≤τ i := fun _ => show (0:ℝ)≤t by exact_mod_cast ht
  have hu := congrFun (physical D g y₀ α F A hh) ()
  simpa [Higher.sample,τ,Higher.signal,F,power_zero] using hu

theorem expression_exact {e : ReadExpr} (ha : Pinned o A x)
    (hb : availableAt (T o) e=true) (hk : needs e≤m) :
    E (formula (bank o.n (newtonRow o) m) o.n e) x=readExpr D g y₀ α A e := by
  induction e with
  | scalar q => simp [formula,E,readExpr]
  | moment k p t =>
    change k≤m at hk
    have ht := (of_decide_eq_true hb).1
    rw [formula,scaled,response A ha.1 ha.2 p hk,power_zero,test_scale,
      readExpr,raw_moment D g y₀ α A k p t ht]
    simp [←mul_assoc,←mul_pow]
  | add s t hs ht =>
    rw [availableAt,Bool.and_eq_true] at hb
    rw [needs,max_le_iff] at hk
    rw [formula,added,hs hb.1 hk.1,ht hb.2 hk.2,readExpr]
  | mul s t hs ht =>
    rw [availableAt,Bool.and_eq_true] at hb
    rw [needs,max_le_iff] at hk
    rw [formula,Fiber.product,hs hb.1 hk.1,ht hb.2 hk.2,readExpr]

end Kasumi.Condition
#print axioms Kasumi.Condition.raw_moment
#print axioms Kasumi.Condition.expression_exact
