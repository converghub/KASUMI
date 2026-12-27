import WindowAnswers

/-! The executable compact record can answer rational point queries without
the general search. The separate physical test may exclude more points. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Fiber
variable {B : List Span} {a : Buried.Range} {o : PressureScan.Data}
variable {A : Train a} {grid : List ℚ} {η : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)

def admitted (o : PressureScan.Data) (B : List Span) (grid : List ℚ) (η : ℚ) :=
  decide ((∀ r∈B, r.1≤r.2) ∧ o.n=B.length ∧ ready (plain o) grid η=true)

theorem admitted_iff :
    admitted o B grid η=true ↔ Sound B ∧ o.n=B.length ∧ ready (plain o) grid η=true :=
  by simp only [admitted,Sound,decide_eq_true_eq]

theorem admitted_basis (hi : admitted o B grid η=true) :
    ∃ a, Basis o a := by
  have hp : prepare (plain o) [] grid η=true := by simp [prepare,(admitted_iff.mp hi).2.2]
  obtain ⟨a,h⟩ := enabled hp
  exact ⟨a,lift_basis h.base⟩

theorem total (hi : admitted o B grid η=true) :
    ∃ v, broadSolve (plain o) (testsFor o B) grid η=some v := by
  rw [broadSolve,if_pos (admitted_iff.mp hi).2.2]
  split <;> exact ⟨_,rfl⟩

abbrev Record := Span × List Span

def compact (o : PressureScan.Data) (B : List Span) : Record :=
  let t := table (fixedPart (plain o)) B
  (trim (limitsQ (plain o)) t,prune (holes t))

def allows (J : Record) (q : ℚ) :=
  decide (J.1.1≤q ∧ q≤J.1.2 ∧ ∀ r∈J.2, q≤r.1 ∨ r.2≤q)

def probe (o : PressureScan.Data) (J : Record) (q : ℚ) :=
  allows J q && candidate (plain o) q

theorem record_size (o : PressureScan.Data) (B : List Span) :
    (compact o B).2.length≤B.length := stock_size _ _

theorem record_test (h : Basis o a) (hc : Sound B) (he : o.n=B.length)
    (ha : FitsScan D g y₀ α A (plain o).n (plain o).s (plain o).ε (realRow (plain o).raw))
    {q : ℚ} (hq : (q:ℝ)=Buried.product A) :
    allows (compact o B) q=true ↔ Compatible A.points B := by
  have hx := (enters_table D g y₀ α (P:=[]) (plain_basis h) (A:=A) ⟨ha,by simp⟩).1
  have hp := pinned_of_fits D g y₀ α (plain_basis h) ha
  have hv := box_holes (limitsQ (plain o)) (table (fixedPart (plain o)) B) (Buried.product A)
  rw [and_iff_right hx,table_pass hp hc (hp.1.trans he),←prune_correct,←hq] at hv
  rw [←hv]
  simp only [allows,compact,decide_eq_true_eq,Fiber.interval,Set.mem_Icc,avoids,Rat.cast_le,and_assoc]

theorem point_decision (h : Basis o a) (hc : Sound B) (he : o.n=B.length) (q : ℚ) :
    probe o (compact o B) q=true ↔
      ∃ A : Train a, FromRaw D g y₀ α o B A ∧ (q:ℝ)=Buried.product A := by
  have hp := plain_basis h
  have hn : 0<(plain o).n := Nat.lt_of_lt_of_le (by decide) hp.length
  have hs : 0≤(plain o).s := by exact_mod_cast hp.sample
  rw [probe,Bool.and_eq_true,candidate_exact _ hp.model _ hn hs,
    slice_iff D g y₀ α hn hp.sample hp.count]
  constructor
  · rintro ⟨hw,A,ha,hq⟩
    exact ⟨A,⟨ha.1,ha.2.1,(record_test D g y₀ α h hc he ha hq).mp hw⟩,hq⟩
  rintro ⟨A,⟨hl,hh,hw⟩,hq⟩
  have ha := wide_measure D g y₀ α h hl hh
  exact ⟨(record_test D g y₀ α h hc he ha hq).mpr hw,A,ha,hq⟩

end Kasumi.Window
#print axioms Kasumi.Window.admitted_iff
#print axioms Kasumi.Window.admitted_basis
#print axioms Kasumi.Window.total
#print axioms Kasumi.Window.record_size
#print axioms Kasumi.Window.record_test
#print axioms Kasumi.Window.point_decision
