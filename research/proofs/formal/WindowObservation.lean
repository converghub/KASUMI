import WindowBands
import RawRankObservation

/-! Unknown assignment of possibly nested intervals, with each reading
used once. Exact equivalence also holds with repeated roots. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Fiber
variable {U V : List ℝ} {B : List Span} {l u : ℚ}
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y : ℝ}
variable {m n : ℕ} {I : Span}
open BuriedFV
variable {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

theorem reads (h : Basis o a) (hs : Sound B) (he : o.n=B.length)
    (ha : FitsScan D g y₀ α A o.n o.s o.ε (realRow o.raw)) :
    (∀ b∈collect o B, Holds b (Buried.product A)) ↔ Compatible A.points B := by
  have hv : Buried.product A∈interval (limitsQ o) :=
    (enters_table D g y₀ α (P:=[]) h (A:=A) ⟨ha,by simp⟩).1
  exact compatible (pinned_of_fits D g y₀ α h ha) hs he hv

def testsFor (o : PressureScan.Data) (B : List Span) := collect (plain o) B

theorem raw_fit (h : Basis o a) (hs : Sound B) (he : o.n=B.length) :
    Conforms (a:=a) D g y₀ α (plain o) (testsFor o B) = FromRaw D g y₀ α o B := by
  funext A
  apply propext
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨ha.1,ha.2.1,(reads D g y₀ α (plain_basis h) hs he ha).mp hb⟩
  rintro ⟨hl,hh,hb⟩
  have ha := wide_measure D g y₀ α h hl hh
  exact ⟨ha,(reads D g y₀ α (plain_basis h) hs he ha).mpr hb⟩

theorem no_report (hs : Sound B) (he : o.n=B.length)
    (hr : broadSolve (plain o) (testsFor o B) grid η=some none) :
    ∃ a, Basis o a ∧ ¬ ∃ A : Train a, FromRaw D g y₀ α o B A := by
  obtain ⟨a,h,hn⟩ := broad_absent hr D g y₀ α
  rw [raw_fit D g y₀ α (lift_basis h) hs he] at hn
  exact ⟨a,lift_basis h,hn⟩

end Kasumi.Window
#print axioms Kasumi.Window.reads
#print axioms Kasumi.Window.raw_fit
#print axioms Kasumi.Window.no_report
