import RawRankMatching
import ConditionGeneralStrict
import ConditionPrefix

/-! The feasible family uses just a fixed history through degree N−1 and unlabelled raw interval observations. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}
open BuriedFV
variable {B : List Span} {rs : List Cut} {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def Watch (o : PressureScan.Data) (rs : List Cut) (A : Train a) :=
  FitsScan D g y₀ α A o.n o.s o.ε (realRow o.raw) ∧ ∀ r∈rs, Accept A.points r

def FromRaw (o : PressureScan.Data) (B : List Span) (A : Train a) :=
  A.points.length=o.n ∧ Agrees D g y₀ α A o.s o.n (realRow o.raw) ∧ Compatible A.points B

theorem exact_reads (h : Basis o a) (rs : List Cut) :
    Conforms (a:=a) D g y₀ α o (evidence o rs)=Watch D g y₀ α o rs := by
  funext A
  apply propext
  rw [Conforms,Watch]
  apply and_congr_right
  intro hs
  have hv : Buried.product A∈Fiber.interval (limitsQ o) :=
    (enters_table D g y₀ α (P:=[]) h (A:=A) ⟨hs,by simp⟩).1
  rw [evidence,List.forall_mem_singleton,span_holds,bundle,
    pack_exact (pinned_of_fits D g y₀ α h hs),and_iff_right hv]

theorem exact_raw (h : Basis o a) (hc : Chain B) (he : o.n=B.length) :
    Conforms (a:=a) D g y₀ α (plain o) (evidence (plain o) (cuts B))=
      FromRaw D g y₀ α o B := by
  rw [exact_reads D g y₀ α (plain_basis h)]
  funext A
  apply propext
  constructor
  · rintro ⟨hs,hr⟩
    exact ⟨hs.1,hs.2.1,(matching hc (hs.1.trans he)).mp hr⟩
  rintro ⟨hl,hs,hr⟩
  exact ⟨wide_measure D g y₀ α h hl hs,(matching hc (hl.trans he)).mpr hr⟩

theorem lift_basis (h : Basis (plain o) a) : Basis o a :=
  ⟨h.model,h.length,h.sample,h.count⟩

theorem raw_empty (hc : Chain B) (he : o.n=B.length)
    (hr : broadSolve (plain o) (evidence (plain o) (cuts B)) grid η=some none) :
    ∃ a, Basis o a ∧ ¬ ∃ A : Train a, FromRaw D g y₀ α o B A := by
  obtain ⟨a,h,hn⟩ := broad_absent hr D g y₀ α
  rw [exact_raw D g y₀ α (lift_basis h) hc he] at hn
  exact ⟨a,lift_basis h,hn⟩

end Kasumi.RawRank
#print axioms Kasumi.RawRank.exact_reads
#print axioms Kasumi.RawRank.exact_raw
#print axioms Kasumi.RawRank.lift_basis
#print axioms Kasumi.RawRank.raw_empty
