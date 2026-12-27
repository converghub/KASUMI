import PressureWorkSupportPair

/-! Both signs occur somewhere on the continuum exactly when a negative endpoint and a finite positive witness exist. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable (k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  (u : Vec E) (p : Vec V) (f : Vec E) (z : ℝ → Vec V) (R₂ : ℝ → ℝ)

include hs hw

theorem lowest_work (t : ℝ) (ht : t ∈ Domain) :
    min (workAt g k u p f 0) (workAt g k u p f 1) ≤ workAt g k u p f t := by
  have h₀ : (0:ℝ) ∈ Domain := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Domain := ⟨zero_le_one,le_rfl⟩
  rw [workAt,dif_pos h₀,first_graph,workAt,dif_pos h₁,last_graph g k hs,
    workAt,dif_pos ht]
  exact work_floor g k ht hs (solved ..) hw (solved ..) (solved ..) p f

theorem crossing_iff :
    let F := workAt g k u p f
    let o := exactOracle g k u p f
    ((∃ a ∈ Domain, F a < 0) ∧ ∃ b ∈ Domain, 0 < F b) ↔
      (min (F 0) (F 1) < 0 ∧ ∃ n, 0 < peakLower o n) := by
  refine and_congr ?_ (peak_decision g k hs hw u p f).2.1
  constructor
  · rintro ⟨a,ha,h⟩
    exact (lowest_work g k hs hw u p f a ha).trans_lt h
  intro h
  rcases min_lt_iff.mp h with hh|hh
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,hh⟩
  exact ⟨1,⟨zero_le_one,le_rfl⟩,hh⟩

theorem two_trial_limit {I : Type*} {s : Finset I} {r : I → ℝ} {T : ℝ}
    :
    let a := fun i => planeAt g k u p f z (r i) 0
    let m := fun i => slopeAt g k u p z (r i)
    fromOne s a m T ∨ fromPair s a m T → ∀ y ∈ Domain, workAt g k u p f y ≤ T := by
  refine support_limit (fun i _ y hy => ?_)
  have he := plane_gap g k hs hw u p f z (r i) y hy
  have hn : 0 ≤ energy (interpolate g k hy) (z (r i)-solution (interpolate g k hy) u 0)/2 :=
    div_nonneg (energy_nn ..) zero_le_two
  apply le_trans (sub_nonneg.mp (hn.trans_eq he.symm))
  apply le_of_eq
  unfold planeAt slopeAt
  ring

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.lowest_work
#print axioms Kasumi.PressureWork.crossing_iff
#print axioms Kasumi.PressureWork.two_trial_limit
