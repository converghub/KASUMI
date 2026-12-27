import FanTwin

/-! Every continuous scalar on the two-pressure parameter square takes the same value at a separated pair. The construction follows two edges of a rectangle and uses only the intermediate value theorem. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

def stepWidth (a : Range) := (a.hi-a.lo)/4
def separation (a : Range) :=
  16/(a.lo+stepWidth a+3)^2-16/(a.hi-stepWidth a+3)^2
def singleFloor (a : Range) (n : ℕ) (t : ℝ) := t*n*stepWidth a*separation a

theorem two_edges {d : ℝ} (hd : 0 ≤ d) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 d)) (hg : ContinuousOn g (Icc 0 d))
    (h₁ : f d=g 0) (h₂ : g d= -f 0) :
    (∃ x ∈ Icc 0 d, f x=0) ∨ (∃ x ∈ Icc 0 d, g x=0) := by
  rcases le_total (f 0) 0 with he|he
  · rcases le_total (f d) 0 with hh|hh
    · exact Or.inr (intermediate_value_Icc hd hg
        (show (0:ℝ) ∈ Icc (g 0) (g d) from
          ⟨by linarith only [hh,h₁],by linarith only [he,h₂]⟩))
    exact Or.inl (intermediate_value_Icc hd hf ⟨he,hh⟩)
  rcases le_total (f d) 0 with hh|hh
  · exact Or.inl (intermediate_value_Icc' hd hf ⟨hh,he⟩)
  exact Or.inr (intermediate_value_Icc' hd hg
    (show (0:ℝ) ∈ Icc (g d) (g 0) from ⟨by linarith only [he,h₂],by linarith only [hh,h₁]⟩))

theorem width_pos {a : Range} (ha : a.lo < a.hi) : 0 < stepWidth a :=
  div_pos (sub_pos.mpr ha) (by norm_num)

theorem separation_pos {a : Range} (ha : a.lo < a.hi) : 0 < separation a := by
  have hp : 0 < a.lo+stepWidth a+3 := by linarith only [a.strong,width_pos ha]
  have hh : a.lo+stepWidth a+3 < a.hi-stepWidth a+3 := by
    unfold stepWidth;linarith only [ha]
  exact sub_pos.mpr (div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos hp)
    (pow_lt_pow_left₀ hh hp.le (by decide)))

theorem single_positive {a : Range} {n : ℕ} {t : ℝ}
    (ha : a.lo < a.hi) (hn : 0 < n) (ht : 0 < t) : 0 < singleFloor a n t :=
  mul_pos (mul_pos (mul_pos ht (by positivity)) (width_pos ha)) (separation_pos ha)

def separated (a : Range) (v : Channels) :=
  v.1 ∈ Icc a.lo (a.lo+stepWidth a) ∧ v.2 ∈ Icc (a.hi-stepWidth a) a.hi

theorem contained {a : Range} {v : Channels} (hv : separated a v) : v ∈ parameterBox a := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hv
  unfold stepWidth at *
  exact ⟨⟨h₁,by linarith only [a.valid,h₂]⟩,⟨by linarith only [a.valid,h₃],h₄⟩⟩

theorem repeated_value {a : Range} (ha : a.lo < a.hi) {F : Channels → ℝ}
    (hf : ContinuousOn F (parameterBox a)) :
    ∃ v w, separated a v ∧ separated a w ∧ F v=F w ∧
      (w.1-v.1=stepWidth a ∨ v.2-w.2=stepWidth a) := by
  let d := stepWidth a
  let A := fun x => (a.lo,a.hi-d+x)
  let B := fun x => (a.lo+d,a.hi-x)
  let C := fun x => (a.lo+x,a.hi)
  let D := fun x => (a.lo+d-x,a.hi-d)
  have hA (x : ℝ) (hx : x ∈ Icc 0 d) : separated a (A x) := by
    dsimp [separated,A,d] at *
    exact ⟨⟨le_rfl,by linarith only [width_pos ha]⟩,
      ⟨by linarith only [hx.1],by linarith only [hx.2]⟩⟩
  have hB (x : ℝ) (hx : x ∈ Icc 0 d) : separated a (B x) := by
    dsimp [separated,B,d] at *
    exact ⟨⟨by linarith only [width_pos ha],le_rfl⟩,
      ⟨by linarith only [hx.2],by linarith only [hx.1]⟩⟩
  have hC (x : ℝ) (hx : x ∈ Icc 0 d) : separated a (C x) := by
    dsimp [separated,C,d] at *
    exact ⟨⟨by linarith only [hx.1],by linarith only [hx.2]⟩,
      ⟨by linarith only [width_pos ha],le_rfl⟩⟩
  have hD (x : ℝ) (hx : x ∈ Icc 0 d) : separated a (D x) := by
    dsimp [separated,D,d] at *
    exact ⟨⟨by linarith only [hx.2],by linarith only [hx.1]⟩,
      ⟨le_rfl,by linarith only [width_pos ha]⟩⟩
  have hu (G : ℝ → Channels) (hc : Continuous G)
      (hh : ∀ x ∈ Icc 0 d, separated a (G x)) : ContinuousOn (F ∘ G) (Icc 0 d) :=
    hf.comp hc.continuousOn (fun x hx => contained (hh x hx))
  have h₁ := (hu A (by unfold A;fun_prop) hA).sub (hu B (by unfold B;fun_prop) hB)
  have h₂ := (hu C (by unfold C;fun_prop) hC).sub (hu D (by unfold D;fun_prop) hD)
  rcases two_edges (width_pos ha).le h₁ h₂
    (by simp [A,B,C,D,d]) (by simp [A,B,C,D,d]) with ⟨x,hx,he⟩|⟨x,hx,he⟩
  · exact ⟨A x,B x,hA x hx,hB x hx,sub_eq_zero.mp he,Or.inl (by simp [A,B,d])⟩
  exact ⟨C x,D x,hC x hx,hD x hx,sub_eq_zero.mp he,Or.inr (by simp [C,D,d])⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.two_edges
#print axioms Kasumi.Fan.width_pos
#print axioms Kasumi.Fan.separation_pos
#print axioms Kasumi.Fan.single_positive
#print axioms Kasumi.Fan.contained
#print axioms Kasumi.Fan.repeated_value
