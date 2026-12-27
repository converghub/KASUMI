import RawRankWinners
import RawRankVerified

/-! Keep two of the original bounds with their rank labels after sorting. The posterior itself, not just its radius, is preserved. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}
open BuriedFV
variable {B : List Span} {rs : List Cut} {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {J : Span} {S : List Band}

def keep (o : PressureScan.Data) (cs : List Cut) := winners (fixedPart o) (limitsQ o) cs

theorem kept (o : PressureScan.Data) (rs : List Cut) :
    (keep o rs).length≤2 ∧ keep o rs⊆rs := two ..

theorem selected_reads (ha : Pinned o A x) (hi : x∈Fiber.interval (limitsQ o)) (cs : List Cut) :
    (∀ c∈keep o cs, Accept A.points c) ↔ ∀ c∈cs, Accept A.points c := by
  have ht := minimal_ends (x:=x) (fixedPart o) (limitsQ o) cs
  simp only [slab_exact ha,and_iff_right hi] at ht
  exact ht

def retained (o : PressureScan.Data) (B : List Span) := keep (plain o) (cuts B)

theorem recovery_record (h : Basis o a) (hc : Chain B) (hn : o.n=B.length) :
    FromRaw (a:=a) D g y₀ α o B=Watch D g y₀ α (plain o) (retained o B) := by
  rw [←exact_raw D g y₀ α h hc hn,exact_reads D g y₀ α (plain_basis h)]
  funext A
  apply propext
  rw [Watch,Watch]
  apply and_congr_right
  intro hs
  exact (selected_reads (pinned_of_fits D g y₀ α (plain_basis h) hs)
    (enters_table D g y₀ α (P:=[]) (plain_basis h) (A:=A) ⟨hs,by simp⟩).1 _).symm

end Kasumi.RawRank
#print axioms Kasumi.RawRank.kept
#print axioms Kasumi.RawRank.selected_reads
#print axioms Kasumi.RawRank.recovery_record
