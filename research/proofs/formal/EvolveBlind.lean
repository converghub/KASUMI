import EvolveActivation

/-! A sensor records gas energy at a space-time point. Pull a set of
such readings back along every stationary material line. -/
noncomputable section
namespace Kasumi.Evolve
open Set Coupled General General.Thermal Metric Finset

abbrev State := Flow Unit Empty Axis

def gas (p : State) := (p.field () 0).e
def agree (S : Set X) (p q : State) := Set.EqOn (gas p) (gas q) S

def past (S : Set X) := {z : X | z ∈ box ∧
    (z 0 = 0 ∨ ∃ t : ℝ, z 0 ≤ t ∧ line z t ∈ S)}

theorem line_line (x : X) (s t : ℝ) : line (line x s) t = line x t := by
  funext k
  cases k using Fin.cases <;> simp [line]

def bump (x : X) (r : ℝ) (z : X) :=
  start (1 - ∑ j : Axis, ((z j.succ - x j.succ) / r)^2)

theorem bump_c1 (x : X) (r : ℝ) : ContDiff ℝ 1 (bump x r) := by
  refine start_smooth.comp (contDiff_const.sub (ContDiff.sum fun j _ => ?_))
  exact (((contDiff_apply ℝ ℝ j.succ).sub contDiff_const).div_const r).pow 2

theorem bump_here (x : X) (r : ℝ) : bump x r x = 1 := by simp [bump, start]

theorem bump_support {x z : X} {r : ℝ} (hr : 0 < r) (h : bump x r z ≠ 0) (s : ℝ) :
    dist (line z s) (line x s) < r := by
  have hsum : ∑ j : Axis, ((z j.succ - x j.succ) / r)^2 < 1 := by
    by_contra! hn
    exact h (by simp [bump, start, max_eq_right (sub_nonpos.mpr hn)])
  apply (dist_pi_lt_iff hr).mpr
  intro i
  cases i using Fin.cases with
  | zero => simpa [line] using hr
  | succ j =>
    have e := (single_le_sum (f := fun k : Axis => ((z k.succ - x k.succ) / r)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)).trans_lt hsum
    rw [sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos hr, div_lt_one hr] at e
    simpa [line, Real.dist_eq] using e

def wait (x : X) (r s : ℝ) : Scalar := fun z => s + (x 0 - s) * bump x r z

theorem wait_admissible (x : X) (r : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (x 0)) :
    Schedule (wait x r s) := by
  refine ⟨⟨contDiff_const.add (contDiff_const.mul (bump_c1 x r)), ?_⟩, ?_⟩
  · intro z t
    simp [wait, bump, line]
  · intro z _
    exact add_nonneg hs.1 (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg _))

theorem hidden {S : Set X} (hS : S ⊆ box) {x : X} (hx : x ∈ box)
    {s : ℝ} (hs : s ∈ Icc 0 (x 0)) (hole : line x s ∉ closure (past S)) :
    ∃ p q : State, Problem p ∧ Problem q ∧ agree S p q ∧
      gas p x - gas q x = beta x * (x 0 - s)^2 := by
  obtain ⟨r,hr,hrb⟩ := Metric.isOpen_iff.mp (isClosed_closure.isOpen_compl)
    (line x s) hole
  refine ⟨lift (deposit (fun _ => s)), lift (deposit (wait x r s)),
    scheduled (constant_schedule hs.1), scheduled (wait_admissible x r hs), ?_, ?_⟩
  · intro z hz
    have hw := hS hz
    by_cases ht : z 0 ≤ s
    · have he : z 0 ≤ wait x r s z :=
        ht.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg _)))
      simp [gas, lift, liftField, deposit, start, max_eq_right (sub_nonpos.mpr he),
        max_eq_right (sub_nonpos.mpr ht)]
    have hb : bump x r z = 0 := by
      by_contra hn
      have hp : line z s ∈ past S := by
        refine ⟨line_box hw ⟨hs.1,hs.2.trans hx.2.1⟩,
          .inr ⟨z 0,le_of_not_ge ht,?_⟩⟩
        rwa [line_line, line_self]
      exact hrb (mem_ball.mpr (bump_support hr hn s)) (subset_closure hp)
    simp [gas, lift, liftField, deposit, wait, hb]
  · simp [gas, lift, liftField, deposit, wait, bump_here, base, direction, start,
      max_eq_left (sub_nonneg.mpr hs.2)]

end Kasumi.Evolve
#print axioms Kasumi.Evolve.line_line
#print axioms Kasumi.Evolve.bump_c1
#print axioms Kasumi.Evolve.bump_here
#print axioms Kasumi.Evolve.bump_support
#print axioms Kasumi.Evolve.wait_admissible
#print axioms Kasumi.Evolve.hidden
