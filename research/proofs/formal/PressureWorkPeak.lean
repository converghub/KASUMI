import PressureWorkSweep
import PressureWorkDecision

/-! An exact pressure computation at each tested parameter eventually decides every strict sign of the worst work error. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable (k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  (u : Vec E) (p : Vec V) (f : Vec E) (z : ℝ → Vec V) (R₂ : ℝ → ℝ)

omit [Fintype V] [Fintype E] in
theorem first_graph :
    interpolate g k (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)=g := by
  simp [interpolate,convex]

include hs in
omit [Fintype V] [Fintype E] in
theorem last_graph :
    interpolate g k (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)=k := by
  simp [interpolate,convex,hs.1,hs.2]

include hs hw

theorem all_positive_iff :
    (∀ t ∈ Domain, 0 < workAt g k u p f t) ↔
    0 < workAt g k u p f 0 ∧ 0 < workAt g k u p f 1 := by
  have h₀ : (0:ℝ) ∈ Domain := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Domain := ⟨zero_le_one,le_rfl⟩
  refine ⟨fun h => ⟨h _ h₀,h _ h₁⟩,?_⟩
  rintro ⟨ha,hb⟩ t ht
  rw [workAt,dif_pos h₀,first_graph] at ha
  rw [workAt,dif_pos h₁,last_graph g k hs] at hb
  rw [workAt,dif_pos ht]
  exact (lt_min ha hb).trans_le (work_floor g k ht hs (solved ..) hw (solved ..)
    (solved ..) p f)

theorem peak_decision :
    let F := workAt g k u p f
    let o := exactOracle g k u p f
    ((∀ t ∈ Domain, F t < 0) ↔ ∃ n, peakUpper o n < 0) ∧
    ((∃ t ∈ Domain, 0 < F t) ↔ ∃ n, 0 < peakLower o n) ∧
    ((∀ n, peakLower o n ≤ 0 ∧ 0 ≤ peakUpper o n) ↔
      (∃ t ∈ Domain, F t=0) ∧ ∀ y ∈ Domain, F y ≤ 0) := by
  have he := exact_cuts g k hs hw u p f
  have hz : ∀ t ∈ Domain, (exactOracle g k u p f t).defect=0 := fun _ _ => zero_div _
  exact ⟨negative_iff he hz,positive_iff he hz,undecided_iff he hz⟩

theorem exact_worst {b : ℝ} (hb : b ∈ Domain)
    (hm : sqN (k.s-g.s) (exactTrial g k u b) = sqN (k.s-g.s) p) :
    ∀ y ∈ Domain, workAt g k u p f y ≤ workAt g k u p f b := by
  apply stationary (exact_cuts g k hs hw u p f) hb (zero_div _)
  intro y _
  change (y-b)*slopeAt _ _ _ _ _ _ ≤ _
  rw [storage_rate g k hs hw,hm,sub_self,zero_div,mul_zero]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.first_graph
#print axioms Kasumi.PressureWork.last_graph
#print axioms Kasumi.PressureWork.all_positive_iff
#print axioms Kasumi.PressureWork.peak_decision
#print axioms Kasumi.PressureWork.exact_worst
