import PressureWorkProbe

/-! Global flux minimization to a certified accuracy by rational comparisons, with no differentiability assumptions. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

structure Cell where
  lo : ℝ
  hi : ℝ
  witness : ℝ

def Bracket (U V C H : ℝ) (a : Cell) :=
  0 ≤ a.lo ∧ (∀ y ∈ Set.Icc (0:ℝ) 1, a.lo ≤ shape U V C H y) ∧
  a.witness ∈ Set.Icc (0:ℝ) 1 ∧ shape U V C H a.witness ≤ a.hi

def narrow (U V C H : ℝ) (a : Cell) : Cell :=
  let m := (a.lo+a.hi)/2
  if 0 ≤ verdict U V C H m then ⟨m,a.hi,a.witness⟩ else ⟨a.lo,m,probe U V C H m⟩

def rounds (U V C H : ℝ) (a : Cell) : ℕ → Cell
  | 0 => a
  | n+1 => narrow U V C H (rounds U V C H a n)

variable {U V C H : ℝ} {a : Cell} (ok : Feasible U V C H) (ha : Bracket U V C H a)

include ok in
theorem initial {e : ℝ} (he : Real.sqrt V ≤ e) : Bracket U V C H ⟨0,e,1⟩ := by
  refine ⟨le_rfl,fun y hy => add_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) ok.1)
    (Real.sqrt_nonneg _),⟨zero_le_one,le_rfl⟩,?_⟩
  simpa [shape,(ends U V C).2]

include ha ok
theorem narrowing : Bracket U V C H (narrow U V C H a) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := ha
  have hm : 0 ≤ (a.lo+a.hi)/2 :=
    div_nonneg (add_nonneg h₀ (h₀.trans ((h₁ _ h₂).trans h₃))) zero_le_two
  simp only [narrow]
  split_ifs with hv
  · exact ⟨hm,(rational_test ok hm).mp hv,h₂,h₃⟩
  exact ⟨h₀,h₁,probe_mem hm _ _ _ _,(lt_of_not_ge (fun hs => hv
    ((probe_test ok hm).mpr hs))).le⟩

theorem interval (n : ℕ) :
    let z := rounds U V C H a n
    Bracket U V C H z ∧ z.hi-z.lo = (a.hi-a.lo)/2^n := by
  induction n with
  | zero => exact ⟨ha,by simp [rounds]⟩
  | succ n ih =>
    obtain ⟨hb,hw⟩ := ih
    refine ⟨narrowing ok hb,?_⟩
    rw [show (a.hi-a.lo)/2^(n+1)=(a.hi-a.lo)/2^n/2 by rw [pow_succ]; ring,←hw]
    simp only [rounds,narrow]
    split_ifs <;> ring

theorem guarantee (n : ℕ) (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    let z := rounds U V C H a n
    shape U V C H z.witness ≤ shape U V C H y + (a.hi-a.lo)/2^n := by
  obtain ⟨⟨_,hl,_,hu⟩,hw⟩ := interval ok ha n
  exact hu.trans (by linarith only [hl y hy,hw])

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.initial
#print axioms Kasumi.PressureWork.narrowing
#print axioms Kasumi.PressureWork.interval
#print axioms Kasumi.PressureWork.guarantee
