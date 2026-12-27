import ConditionExpression

/-! One shared Newton table evaluates finitely many nonlinear constraints. Products across different calibrated instruments and sampling epochs are allowed. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

structure Constraint where
  expr : ReadExpr
  center : ℚ
  error : ℚ
  deriving Repr

variable {J : List Constraint} {b : Constraint}

def demand : List Constraint → ℕ
  | [] => 0
  | b::J => max (needs b.expr) (demand J)

def checked (o : PressureScan.Data) (J : List Constraint) :=
  decide (∀ b∈J, availableAt (T o) b.expr=true ∧ 0≤b.error)

def convertBand (arr : Array Pol) (N : ℕ) (b : Constraint) : Band :=
  ⟨formula arr N b.expr,b.center-b.error,b.center+b.error⟩

def convertAll (o : PressureScan.Data) (J : List Constraint) : List Band :=
  let arr := bank o.n (newtonRow o) (demand J)
  J.map (convertBand arr o.n)

def inBand (A : Train a) (b : Constraint) :=
  |readExpr D g y₀ α A b.expr-b.center| ≤ b.error

def sensorData (o : PressureScan.Data) (J : List Constraint) (A : Train a) :=
  FitsScan D g y₀ α A o.n o.s o.ε (realRow o.raw) ∧ ∀ b∈J, inBand D g y₀ α A b

def sensorPrefix (o : PressureScan.Data) (J : List Constraint) (A : Train a) :=
  A.points.length=o.n ∧ Agrees D g y₀ α A o.s o.n (realRow o.raw) ∧
    ∀ b∈J, inBand D g y₀ α A b

def polynomialSolve (o : PressureScan.Data) (J : List Constraint) (grid : List ℚ) (η : ℚ) :=
  if checked o J then broadSolve o (convertAll o J) grid η else none

theorem polynomial_checked {w : Option Summary} (hr : polynomialSolve o J grid η=some w) :
    checked o J=true ∧ broadSolve o (convertAll o J) grid η=some w := by
  rw [polynomialSolve] at hr
  split at hr
  · exact ⟨‹_›,hr⟩
  cases hr

theorem supplied (hb : b∈J) : needs b.expr≤demand J := by
  induction J with
  | nil => contradiction
  | cons x J ih =>
    rw [demand]
    rcases List.mem_cons.mp hb with rfl|h
    · exact le_max_left _ _
    exact (ih h).trans (le_max_right _ _)

theorem sensor_equiv (h : Basis o a) (hc : checked o J=true) :
    sensorData D g y₀ α o J A ↔ Conforms D g y₀ α o (convertAll o J) A := by
  rw [sensorData,Conforms]
  refine and_congr_right fun hh => ?_
  have hp := pinned_of_fits D g y₀ α h hh
  simp only [convertAll,List.forall_mem_map]
  refine forall_congr' fun b => forall_congr' fun hb => ?_
  rw [Holds,convertBand,Set.mem_Icc]
  dsimp only
  rw [expression_exact D g y₀ α hp (of_decide_eq_true hc b hb).1 (supplied hb),
    inBand,Rat.cast_sub,Rat.cast_add,abs_le]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith only [hl,hu]

theorem sensor_iff (h : Basis o a) :
    sensorData D g y₀ α (plain o) J A ↔ sensorPrefix D g y₀ α o J A :=
  ⟨fun h₁ => ⟨h₁.1.1,h₁.1.2.1,h₁.2⟩,fun h₁ =>
    ⟨wide_measure D g y₀ α h h₁.1 h₁.2.1,h₁.2.2⟩⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.polynomial_checked
#print axioms Kasumi.Condition.supplied
#print axioms Kasumi.Condition.sensor_equiv
#print axioms Kasumi.Condition.sensor_iff
