import ConditionDegree
import ConditionPinned

/-! A sign change on a measurement and both error limits preserves every admissible observation. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open Buried.Moment Buried.Moment.Higher

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}

variable {p q : Pol} {n : ℕ}

def reverseIf (r : Bool) (b : Band) : Band :=
  if r then ⟨Fiber.scale (-1) b.p,-b.hi,-b.lo⟩ else b

def polarity (r : Bool) : ℝ := if r then -1 else 1

theorem reverse_eval (r : Bool) (b : Band) (x : ℝ) :
    E (reverseIf r b).p x=polarity r * E b.p x := by
  cases r <;> simp [reverseIf,polarity,scaled]

theorem reverse_exact (r : Bool) (b : Band) (x : ℝ) :
    Holds (reverseIf r b) x ↔ Holds b x := by
  cases r <;> simp [Holds,reverseIf,scaled,and_comm]

def uphill (p : Pol) := decide (Q p 0<Q p 1)

theorem short_poly (hp : p.length≤2) (x : ℝ) :
    E p x=(1-x)*E p 0+x*E p 1 := by
  rcases p with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> simp [E] at hp ⊢ <;> ring

theorem tilt (hp : p.length≤2) (hxy : x≤y) :
    polarity (uphill p)*E p y≤polarity (uphill p)*E p x := by
  rw [short_poly hp x,short_poly hp y]
  have h : (Q p 0<Q p 1) ↔ E p 0<E p 1 := by
    rw [←Rat.cast_lt (K:=ℝ),Q_cast,Q_cast,Rat.cast_zero,Rat.cast_one]
  by_cases hg : Q p 0<Q p 1
  · simp only [polarity,uphill,decide_eq_true_eq.mpr hg,if_true]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (h.mp hg).le)]
  simp only [polarity,uphill,decide_eq_false hg,Bool.false_eq_true,if_false]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (le_of_not_gt (mt h.mpr hg)))]

end Kasumi.Condition
#print axioms Kasumi.Condition.reverse_eval
#print axioms Kasumi.Condition.reverse_exact
#print axioms Kasumi.Condition.short_poly
#print axioms Kasumi.Condition.tilt
