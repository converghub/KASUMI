import SimplexExposure

/-! A nonzero discrete constant-test residual at zero cell imbalance.
Only the face quadrature changes between the two results. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

def spaceRule3 := areaRule collapsed3 uniform3

theorem cap_error (a : ℝ) (c : Coeff Space) :
    flowTest spaceRule3 (corrected a c) testY - flowTest spaceRule4 (corrected a c) testY =
      -a^2/4900 := by
  unfold spaceRule3 spaceRule4
  rw [tested_total,tested_total,tested_moment _ _ collapsed3 (by decide),
    tested_moment _ _ collapsed4 (by decide),sixth_order_three,sixth_order_four]
  unfold exposedMoment
  ring

theorem corrected_degree (a : ℝ) (c : Coeff Space) (i : Space) :
    Poly 4 (corrected a c i) := poly_updated (pulled_degree a) _ c i

theorem form_error (a : ℝ) (c : Coeff Space) :
    skew spaceVolume3 spaceRule3 (corrected a c) testY (fun _ => 1) -
    skew spaceVolume3 spaceRule4 (corrected a c) testY (fun _ => 1) =
      -a^2/9800 := by
  rw [skew_constant,skew_constant]
  linarith [cap_error a c]

theorem exact_alias (a : ℝ) :
    ∃ c : Coeff Space,
      (∀ b, assembled c b = divergence (pulled a) (node b)) ∧
      rate spaceFaces (corrected a c) = (fun _ => 0) ∧
      divergence (corrected a c) = (fun _ => 0) ∧
      skew spaceVolume3 spaceRule3 (corrected a c) testY (fun _ => 1) = -a^2/9800 ∧
      skew spaceVolume3 spaceRule4 (corrected a c) testY (fun _ => 1) = 0 := by
  obtain ⟨c,h,_⟩ := assembled_result (n := 3) (by decide)
    (fun b : Index Space 3 => divergence (pulled a) (node b))
  have ht : incidence (fun _ : Side Space => (0 : ℝ)) = 0 := by simp [incidence]
  obtain ⟨hr,hz⟩ := balanced (n := 3) (by decide) spaceFaces (pulled_degree a)
    (fun _ => 0) ht c (congrFun h)
  have he := constant3 (corrected_degree a c) test_degree hz
  have hc := form_error a c
  rw [he,sub_zero] at hc
  exact ⟨c,congrFun h,hr,hz,hc,he⟩

theorem manufactured :
    (∀ x, Inside x → 0 < det3 (flare 1) x) ∧
    ∃ c : Coeff Space,
      (∀ b, assembled c b = divergence (pulled 1) (node b)) ∧
      rate spaceFaces (corrected 1 c) = (fun _ => 0) ∧
      divergence (corrected 1 c) = (fun _ => 0) ∧
      skew spaceVolume3 spaceRule3 (corrected 1 c) testY (fun _ => 1) = -1/9800 ∧
      skew spaceVolume3 spaceRule4 (corrected 1 c) testY (fun _ => 1) = 0 := by
  refine ⟨fun _ hx => flare_regular zero_le_one hx,?_⟩
  simpa only [one_pow] using exact_alias 1

end Kasumi.Simplex

#print axioms Kasumi.Simplex.cap_error
#print axioms Kasumi.Simplex.corrected_degree
#print axioms Kasumi.Simplex.form_error
#print axioms Kasumi.Simplex.exact_alias
#print axioms Kasumi.Simplex.manufactured
