import MedianCost

/-! A pair with matching lower sums and the same complete report list. The construction covers zero noise and the whole saturation range. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

def first {K : Type} [_root_.Field K] (q : K) := [0,(1+q)/2,1-q/2]
def second {K : Type} [_root_.Field K] (q : K) := [q/2,(1-q)/2,1]
def common {K : Type} [_root_.Field K] (q : K) := [q/4,1/2,1-q/4]

theorem first_measured (hd : 0≤d) :
    Lobe.measured d (first (reach d)) (common (reach d)) := by
  obtain ⟨h₀,h₁,h₂⟩ := reach_bounds hd
  simp only [Lobe.measured,first,common,List.forall₂_cons,mem_Icc,abs_le]
  refine ⟨?_,?_,?_,List.Forall₂.nil⟩ <;> constructor
    <;> repeat' first | exact And.intro (by linarith only [h₀,h₁,h₂]) (by linarith only [h₀,h₁,h₂]) | apply And.intro

theorem second_measured (hd : 0≤d) :
    Lobe.measured d (second (reach d)) (common (reach d)) := by
  obtain ⟨h₀,h₁,h₂⟩ := reach_bounds hd
  simp only [Lobe.measured,second,common,List.forall₂_cons,mem_Icc,abs_le]
  refine ⟨?_,?_,?_,List.Forall₂.nil⟩ <;> constructor
    <;> repeat' first | exact And.intro (by linarith only [h₀,h₁,h₂]) (by linarith only [h₀,h₁,h₂]) | apply And.intro

theorem first_two (q : ℝ) :
    powers (first q) 1=powers (second q) 1 ∧ powers (first q) 2=powers (second q) 2 := by
  simp only [first,second,powers,testSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  constructor <;> ring

theorem third_gap (q : ℝ) :
    powers (second q) 3/3-powers (first q) 3/3=2*amount q := by
  simp only [first,second,powers,testSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,amount]
  ring

theorem lower_box (hd : 0≤d) {F : ℝ → ℝ → List ℝ → ℝ}
    (hf : ∀ (U V : List ℝ), U.length=3 → Lobe.measured d U V →
      |powers U 3/3-F (powers U 1) (powers U 2) V|≤B) : radius d≤B := by
  have h₁ := (abs_le.mp (hf _ _ rfl (first_measured hd))).1
  have h₂ := (abs_le.mp (hf _ _ rfl (second_measured hd))).2
  rw [(first_two _).1,(first_two _).2] at h₁
  rw [radius]
  linarith only [h₁,h₂,third_gap (reach d)]

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.first_measured
#print axioms Kasumi.Buried.Moment.Higher.Median.second_measured
#print axioms Kasumi.Buried.Moment.Higher.Median.first_two
#print axioms Kasumi.Buried.Moment.Higher.Median.third_gap
#print axioms Kasumi.Buried.Moment.Higher.Median.lower_box
