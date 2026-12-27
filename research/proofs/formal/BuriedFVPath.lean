import BuriedFVEntropy

/-! A variable-step calculation, represented in chronological order. Path is relational and uses the original conservative flux and source equations. Its endpoint is unique. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

inductive Method
  | implicitStep
  | predictor

open Method

def damping (a : Range) (m : Method) (h : ℝ) : ℝ :=
  match m with
  | implicitStep => 1/(1+scale a h)
  | predictor => 1-scale a h

def nextD (a : Range) (m : Method) (z d h : ℝ) : ℝ :=
  match m with
  | implicitStep => backD a z d h
  | predictor => predD a z d h

def evaluation (m : Method) (q r : Row) : Row :=
  match m with
  | implicitStep => r
  | predictor => q

def Allowed (a : Range) (m : Method) (h : ℝ) : Prop :=
  match m with
  | implicitStep => 0 ≤ h
  | predictor => Safe a h

def Legal (a : Range) (m : Method) (H : List ℝ) := ∀ h ∈ H, Allowed a m h

def run (a : Range) (m : Method) (z d : ℝ) : List ℝ → ℝ × ℝ
  | [] => (z,d)
  | h::hs => run a m (z*damping a m h) (nextD a m z d h) hs

def finalRow (a : Range) (m : Method) (D α z d : ℝ) (H : List ℝ) :=
  row a D α (run a m z d H).1 (run a m z d H).2

def Path (D : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (m : Method) : List ℝ → Row → Row → Prop
  | [], q, r => q=r
  | h::hs, q, r => ∃ u, FVStep D L hL h q u (evaluation m q u) ∧ Path D L hL m hs u r

variable {m : Method} {h : ℝ} {H : List ℝ}
theorem factor_be (a : Range) (z h : ℝ) : z*damping a implicitStep h=backZ a z h := by
  simp [damping,backZ,div_eq_mul_inv]

theorem jump (w : Box a z d) (hh : Allowed a m h) :
    Advance a z d (z*damping a m h) (nextD a m z d h) := by
  cases m
  · rw [factor_be]
    exact backward_move w hh
  exact predict_move w hh

theorem advance_path (w : Box a z d) (hh : Legal a m H) :
    Advance a z d (run a m z d H).1 (run a m z d H).2 := by
  induction H generalizing z d with
  | nil => exact identity_move w
  | cons u H ih =>
    have hs := jump w (hh u List.mem_cons_self)
    exact next_move hs (ih hs.output (fun h l => hh h (List.mem_cons_of_mem _ l)))

theorem endpoint_iff {R : Row} (w : Box a z d) (hh : Allowed a m h) :
    FVStep D L hL h (row a D α z d) R (evaluation m (row a D α z d) R) ↔
      R = row a D α (z*damping a m h) (nextD a m z d h) := by
  cases m
  · rw [factor_be]
    exact implicit_equivalence D α L hL hh w
  exact explicit_equivalence D α L hL hh w

theorem path_iff {R : Row} (w : Box a z d) (hh : Legal a m H) :
    Path D L hL m H (row a D α z d) R ↔ R=finalRow a m D α z d H := by
  induction H generalizing z d with
  | nil => exact eq_comm
  | cons u H ih =>
    have hu := hh u List.mem_cons_self
    have hf := jump w hu
    rw [Path]
    simp only [endpoint_iff D α L hL w hu,exists_eq_left]
    exact ih hf.output (fun h l => hh h (List.mem_cons_of_mem _ l))

theorem final_balance (w : Box a z d) (hh : Legal a m H) :
    Balances a L hL (phase a D B α z d) (finalRow a m D α z d H B)
      (heat a z (run a m z d H).1) :=
  conservative D B α L hL (advance_path w hh)

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.factor_be
#print axioms Kasumi.BuriedFV.jump
#print axioms Kasumi.BuriedFV.advance_path
#print axioms Kasumi.BuriedFV.endpoint_iff
#print axioms Kasumi.BuriedFV.path_iff
#print axioms Kasumi.BuriedFV.final_balance
