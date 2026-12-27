import GrainExchangeStencil

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! Eight-corner stencils. Distinct corners may share an index after a
clamp. Merging such terms preserves the partition and the actual centre. -/

abbrev Corner := Bool × Bool × Bool

def side (p : Bool) (t : ℝ) : ℝ := if p then t else 1-t
def cornerWeight (t : V) (c : Corner) :=
  side c.1 (t 0) * side c.2.1 (t 1) * side c.2.2 (t 2)
def bit (c : Corner) (d : Axis) : ℝ :=
  if d=0 then (if c.1 then 1 else 0) else
  if d=1 then (if c.2.1 then 1 else 0) else (if c.2.2 then 1 else 0)
def InCube (t : V) := ∀ d, 0 ≤ t d ∧ t d ≤ 1

theorem corner_nonneg {t : V} (ht : InCube t) (c : Corner) : 0 ≤ cornerWeight t c := by
  have h (s : Bool) (d : Axis) : 0 ≤ side s (t d) := by
    cases s
    · exact sub_nonneg.mpr (ht d).2
    · exact (ht d).1
  exact mul_nonneg (mul_nonneg (h _ _) (h _ _)) (h _ _)

theorem corner_sum (t : V) : ∑ c, cornerWeight t c = 1 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,cornerWeight,side,
    if_true,Bool.false_eq_true,if_false]
  ring

theorem corner_first (t : V) (d : Axis) :
    ∑ c, cornerWeight t c * bit c d = t d := by
  fin_cases d <;>
    simp [Fintype.sum_prod_type,Fintype.sum_bool,cornerWeight,side,bit] <;> ring

theorem corner_interp (o h t : V) :
    (∑ c, cornerWeight t c • (fun d => o d + h d * bit c d : V)) =
      (fun d => o d + h d * t d : V) := by
  funext d
  have move (c : Corner) :
      cornerWeight t c * (h d * bit c d) = h d * (cornerWeight t c * bit c d) := by ring
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,
    move,← sum_mul,← mul_sum,corner_sum,one_mul,corner_first]

variable {Q C : Type*} [Fintype C] [DecidableEq C]
variable (index : Q → Corner → C) (t : Q → V)
def trilinear (h : ∀ q, InCube (t q)) : Stencil Q C where
  w := fun i q => ∑ c, if index q c=i then cornerWeight (t q) c else 0
  nonneg := fun _ q => sum_nonneg fun c _ => by
    split
    · exact corner_nonneg (h q) c
    · exact le_rfl
  partition := by
    intro q
    rw [sum_comm]
    simp [corner_sum]

theorem trilinear_apply (ht : ∀ q, InCube (t q)) (x : C → V) (q : Q) :
    gather (trilinear index t ht) x q =
      ∑ c, cornerWeight (t q) c • x (index q c) := by
  simp only [gather,trilinear,sum_smul,ite_smul,zero_smul]
  rw [sum_comm]
  simp

theorem trilinear_center (ht : ∀ q, InCube (t q)) (x : C → V) (q : Q)
    (o h : V) (hx : ∀ c d, x (index q c) d = o d + h d * bit c d) :
    gather (trilinear index t ht) x q = (fun d => o d + h d * t q d : V) := by
  rw [trilinear_apply,← corner_interp o h (t q)]
  refine sum_congr rfl ?_
  intro c _
  rw [show x (index q c) = (fun d => o d + h d * bit c d : V) from funext (hx c)]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.corner_nonneg
#print axioms Kasumi.GrainExchange.corner_sum
#print axioms Kasumi.GrainExchange.corner_first
#print axioms Kasumi.GrainExchange.corner_interp
#print axioms Kasumi.GrainExchange.trilinear_apply
#print axioms Kasumi.GrainExchange.trilinear_center
