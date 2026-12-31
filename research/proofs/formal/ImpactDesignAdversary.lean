import ImpactDesignPhysical

/-! A single perturbation simultaneously attains the front and slip prices. Every permitted mesh sees the same numerical shift after rescaling by the squared layer count. -/
noncomputable section
namespace Kasumi.Impact.Port.Design
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Atlas.Cylinder (meshStep)
variable {T h b c z u v p r t : ℝ} {m n j k : ℕ} {x y : Heat}

def extreme (p t r : ℝ) : Heat :=
  ![t+2*t/p,0,2*r,14*r,-(2*t/p+16*r)]

def refined (t r : ℝ) : Channel → ℝ
  | .flat | .wide => t
  | .output d => face d.m*r

theorem size (hp : 0 < p) (ht : 0 ≤ t) (hr : 0 ≤ r) (i : Fin 5) :
    |extreme p t r i| ≤ ceiling p t r := by
  have hu := entry_le hp ht r
  have hh : 0 ≤ 2*t/p := by positivity
  fin_cases i
  · exact (abs_of_nonneg (add_nonneg ht hh)).le.trans (le_max_left _ _)
  · exact (show |(0:ℝ)| ≤ _ from abs_zero.le.trans (by linarith only [hr,hu]))
  · exact (abs_of_nonneg (by positivity : 0 ≤ 2*r)).le.trans (by linarith only [hu,hr])
  · exact (abs_of_nonneg (by positivity : 0 ≤ 14*r)).le.trans (by linarith only [hu,hr])
  exact (abs_neg _).le.trans ((abs_of_nonneg (show 0 ≤ 2*t/p+16*r by positivity)).le.trans
    (le_max_right _ _))

theorem action (hp : 0 < p) (T t r : ℝ) :
    response T p (extreme p t r) .flat = t ∧
    response T p (extreme p t r) .wide = -t ∧
    ∀ d, response T p (extreme p t r) (.output d) = -face d.m*r := by
  have he : distribution (extreme p t r) = -(2*t/p) := by
    change 0+2*r+14*r+ -(2*t/p+16*r) = _
    ring
  refine ⟨?_,?_,fun d => ?_⟩
  · rw [response,he]
    exact add_neg_cancel_right t _
  · rw [response,he]
    change t+2*t/p+(1+p)* -(2*t/p) = _
    field_simp
    ring
  change _*(0:ℝ)-threshold _ _ (2*r) (14*r) = _
  rw [mul_zero,threshold]
  ring

theorem saturation (hp : 0 < p) (T : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r) (i : Channel) :
    |response T p (extreme p t r) i| = refined t r i := by
  obtain ⟨h₁,h₂,h₃⟩ := action hp T t r
  cases i with
  | flat => rw [h₁,abs_of_nonneg ht]; rfl
  | wide => rw [h₂,abs_neg,abs_of_nonneg ht]; rfl
  | output d =>
    rw [h₃,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg (face_bounds d.layers).1.le hr)]
    rfl

theorem small {δ : ℝ} (hp : 0 < p) (hd : 0 ≤ δ) (ht : t ≤ δ/(17+2/p)) (hr : r ≤ δ/(17+2/p)) :
    ceiling p t r ≤ δ := by
  have hx : 0 ≤ 2/p := by positivity
  have hh : 0 < 17+2/p := by positivity
  have hu := mul_le_mul_of_nonneg_left ht hx
  have he := div_mul_cancel₀ δ hh.ne'
  rw [ceiling,max_le_iff]
  constructor <;> linarith only [ht,hr,hu,he,
    show 2*t/p = (2/p)*t by ring,show 0 ≤ δ/(17+2/p) by positivity]

end Kasumi.Impact.Port.Design
#print axioms Kasumi.Impact.Port.Design.size
#print axioms Kasumi.Impact.Port.Design.action
#print axioms Kasumi.Impact.Port.Design.saturation
#print axioms Kasumi.Impact.Port.Design.small
