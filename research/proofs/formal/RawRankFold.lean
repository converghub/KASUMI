import RawRankCuts
import ConditionMeasured

/-! Compress arbitrarily many univariate rank inequalities into one rational band on the hidden product. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}

structure Cut where
  level : ℚ
  right : Bool
  cap : ℕ
  deriving Repr, DecidableEq

def Accept (U : List ℝ) (r : Cut) :=
  positive (U.map (fun p => side p r.level r.right))≤r.cap

def slab (P : List ℚ) (I : Span) (r : Cut) :=
  restrictTo I (signs P r.level r.right) (base P r.level) r.cap

def joint (I J : Span) : Span := (max I.1 J.1,min I.2 J.2)

def pack (P : List ℚ) (I : Span) : List Cut → Span
  | [] => I
  | r::rs => joint (slab P I r) (pack P I rs)

theorem common (I J : Span) : x∈Fiber.interval (joint I J) ↔
    x∈Fiber.interval I ∧ x∈Fiber.interval J := by
  simp only [Fiber.interval,Set.mem_Icc,joint,Rat.cast_max,Rat.cast_min,max_le_iff,le_min_iff]
  tauto

theorem slab_exact (ha : Pinned o A x) (I : Span) (r : Cut) :
    x∈Fiber.interval (slab (fixedPart o) I r) ↔ x∈Fiber.interval I ∧ Accept A.points r := by
  rw [slab,exact_cut,Accept,sign_count ha]

theorem pack_exact (ha : Pinned o A x) (I : Span) (rs : List Cut) :
    x∈Fiber.interval (pack (fixedPart o) I rs) ↔
      x∈Fiber.interval I ∧ ∀ r∈rs, Accept A.points r := by
  induction rs with
  | nil => simp [pack]
  | cons r rs ih => rw [pack,common,slab_exact ha,ih,List.forall_mem_cons];tauto

def spanBand (I : Span) : Band := ⟨[-1,0],-I.2,-I.1⟩

theorem span_holds (I : Span) : Holds (spanBand I) x ↔ x∈Fiber.interval I := by
  simp [Holds,spanBand,Fiber.E,Fiber.interval,and_comm]

def bundle (o : PressureScan.Data) (rs : List Cut) := pack (fixedPart o) (limitsQ o) rs

def evidence (o : PressureScan.Data) (rs : List Cut) := [spanBand (bundle o rs)]

end Kasumi.RawRank
#print axioms Kasumi.RawRank.common
#print axioms Kasumi.RawRank.slab_exact
#print axioms Kasumi.RawRank.pack_exact
#print axioms Kasumi.RawRank.span_holds
