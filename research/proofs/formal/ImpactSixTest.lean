import ImpactSixData

/-! Elimination of the two unknown derivatives by summing three supports.
Deleting any one support leaves a rational strictly feasible trial elsewhere. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Six
open Set Site

def candidate (u P T : ℝ) : Reading := ⟨4,0,u,P,T⟩

def Tests (i : Site) (u P T : ℝ) :=
  supportPlane (data i) 4 0 + penalty 1 P T (data i).P (data i).T < u ∧
  supportPlane (candidate u P T) (data i).τ (data i).s +
    penalty 1 P T (data i).P (data i).T < (data i).U

variable {F : Plane → ℝ} {i : Site} {u P T : ℝ}

theorem tests_iff (hf : Reads data F) (i : Site) :
    Allows 1 p u P T F (x i) ↔ Tests i u P T := by
  obtain ⟨hp,ht⟩ := reads_pressure hf i
  rw [Allows,x,(hf i).1,hp,ht]
  rfl

theorem lower_bound (h₁ : Tests A₁ u P T) (h₂ : Tests A₂ u P T) (h₃ : Tests A₃ u P T) :
    500 + penalty 1 P T 20 2 < u := by
  have ha := h₁.1
  have hb := h₂.1
  have hc := h₃.1
  norm_num [supportPlane,data,lowerProbe,probe,penalty] at ha hb hc ⊢
  linarith only [ha,hb,hc]

theorem upper_bound (h₁ : Tests B₁ u P T) (h₂ : Tests B₂ u P T) (h₃ : Tests B₃ u P T) :
    u + penalty 1 P T 20 2 < 501 := by
  have ha := h₁.2
  have hb := h₂.2
  have hc := h₃.2
  norm_num [supportPlane,candidate,data,upperProbe,probe,penalty] at ha hb hc ⊢
  linarith only [ha,hb,hc]

theorem forced (ht : ∀ i ∈ probes, Tests i u P T) : u ∈ Ioo 500 501 := by
  have hn : 0 ≤ penalty 1 P T 20 2 := by unfold penalty; positivity
  refine ⟨lt_of_le_of_lt (le_add_of_nonneg_right hn) (lower_bound ?_ ?_ ?_),
    lt_of_le_of_lt (le_add_of_nonneg_right hn) (upper_bound ?_ ?_ ?_)⟩
  all_goals exact ht _ (by simp [probes])

theorem interior_tests (hu : u ∈ Ioo 500 501) (i : Site) : Tests i u 20 2 := by
  obtain ⟨hl,hr⟩ := hu
  cases i <;> norm_num [Tests,candidate,supportPlane,penalty,data,lowerProbe,upperProbe,probe] <;>
    constructor <;> linarith

def tilt (u a b : ℝ) := candidate u (20+a/100) (2-b/100)

def trial : Site → Reading
  | A₁ => tilt (500-1/1000) (6/5) 0
  | A₂ => tilt (500-1/1000) (-3/5) 1
  | A₃ => tilt (500-1/1000) (-3/5) (-1)
  | B₁ => tilt (501+1/1000) (6/5) 0
  | B₂ => tilt (501+1/1000) (-3/5) 1
  | B₃ => tilt (501+1/1000) (-3/5) (-1)
  | _ => candidate 500 20 2

theorem trial_properties (hi : i ∈ probes) :
    0 < (trial i).P ∧ 0 < (trial i).T ∧ (trial i).U ∉ Ioo 500 501 := by
  rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num [trial,tilt,candidate]

set_option maxHeartbeats 3000000 in
theorem trial_tests (hi : i ∈ probes) (j : Site) (hne : j ≠ i) :
    Tests j (trial i).U (trial i).P (trial i).T := by
  rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl) <;> cases j <;> first
    | exact (hne rfl).elim
    | norm_num [Tests,trial,tilt,candidate,supportPlane,penalty,data,lowerProbe,upperProbe,probe]

theorem trial_allows (hf : Reads data F) (hi : i ∈ probes) :
    ∀ y ∈ without i, Allows 1 p (trial i).U (trial i).P (trial i).T F y := by
  rintro y ⟨⟨j,rfl⟩,hne⟩
  exact (tests_iff hf j).mpr (trial_tests hi j (fun he => hne (congrArg x he)))

end Kasumi.Impact.Envelope.Six
#print axioms Kasumi.Impact.Envelope.Six.tests_iff
#print axioms Kasumi.Impact.Envelope.Six.lower_bound
#print axioms Kasumi.Impact.Envelope.Six.upper_bound
#print axioms Kasumi.Impact.Envelope.Six.forced
#print axioms Kasumi.Impact.Envelope.Six.interior_tests
#print axioms Kasumi.Impact.Envelope.Six.trial_properties
#print axioms Kasumi.Impact.Envelope.Six.trial_tests
#print axioms Kasumi.Impact.Envelope.Six.trial_allows
