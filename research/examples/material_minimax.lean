import material_profile

/-! Sharp recovery costs for the two unresolved corrugations. The extra
normal-traction probe translates both shear states by the same amount. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material
open Set

theorem signed_error (q s : ℝ) : max |q-s| |q - -s| = |q| + |s| := by
  apply le_antisymm
  · exact max_le (abs_sub q s) (by simpa using abs_sub q (-s))
  · have ha := abs_le.mp (le_max_left |q-s| |q - -s|)
    have hb := abs_le.mp (le_max_right |q-s| |q - -s|)
    rw [abs_eq_max_neg,abs_eq_max_neg]
    rcases le_total q (-q) with hx|hx <;> rcases le_total s (-s) with hy|hy <;>
      simp only [max_eq_left hx,max_eq_right hx,max_eq_left hy,max_eq_right hy] <;>
      linarith [ha.1,ha.2,hb.1,hb.2]

theorem minimax {h : ℝ} (hh : 0 < h) :
    (∀ z : ℝ, |tent h z| ≤ 2*h ∧ |-(tent h z)| ≤ 2*h) ∧
    ∀ est : ℝ → ℝ, ∃ z ∈ Icc (-h) 0,
      2*h ≤ max |est z - tent h z| |est z - -(tent h z)| := by
  constructor
  · intro z
    obtain ⟨hn,hu⟩ := tent_bounds hh z
    rw [abs_neg,abs_of_nonneg hn]
    exact ⟨hu,hu⟩
  · intro est
    refine ⟨-h/2,⟨by linarith,by linarith⟩,?_⟩
    rw [signed_error,tent_peak hh,abs_of_pos (by positivity : 0 < 2*h)]
    exact le_add_of_nonneg_left (abs_nonneg _)

theorem gradient_minimax : (max |(0:ℝ)-4| |(0:ℝ) - -4| = 4) ∧
    ∀ q : ℝ, 4 ≤ max |q-4| |q - -4| := by
  constructor
  · rw [signed_error]
    norm_num
  · intro q
    rw [signed_error,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact le_add_of_nonneg_left (abs_nonneg _)

def normal (s : ℝ) : ℝ := 8/9*(s^2-16)-3/2

theorem probe_gap (d : ℝ) : normal (4+d) - normal (-4+d) = 2*(64*d/9) := by
  unfold normal
  ring

theorem probe_iff {d η : ℝ} (hd : 0 < d) (hη : 0 ≤ η) :
    (¬ ∃ y : ℝ, |y - normal (4+d)| ≤ η ∧ |y - normal (-4+d)| ≤ η) ↔ η < 64*d/9 := by
  constructor
  · intro h
    by_contra! hn
    apply h
    refine ⟨(normal (4+d) + normal (-4+d))/2,?_,?_⟩ <;>
      rw [abs_le] <;> constructor <;> linarith only [probe_gap d,hd,hη,hn]
  · rintro ht ⟨y,hp,hm⟩
    linarith only [(abs_le.mp hp).1,(abs_le.mp hm).2,ht,probe_gap d]

theorem probe_sign {d η s y : ℝ} (hs : s^2 = 16) (hη : η < 64*d/9)
    (hy : |y - normal (s+d)| ≤ η) :
    (normal (d+4) + normal (d-4))/2 < y ↔ s = 4 := by
  have h : (s-4)*(s+4) = 0 := by linarith
  rw [add_comm d 4,sub_eq_add_neg,add_comm d (-4)]
  rcases mul_eq_zero.mp h with hp|hm
  · rw [sub_eq_zero.mp hp] at hy ⊢
    exact iff_of_true (by linarith only [(abs_le.mp hy).1,hη,probe_gap d]) rfl
  · have hr : s = -4 := by linarith
    rw [hr] at hy ⊢
    exact iff_of_false (by linarith only [(abs_le.mp hy).2,hη,probe_gap d]) (by norm_num)

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.signed_error
#print axioms Kasumi.FreeBoundary.Material.minimax
#print axioms Kasumi.FreeBoundary.Material.gradient_minimax
#print axioms Kasumi.FreeBoundary.Material.probe_gap
#print axioms Kasumi.FreeBoundary.Material.probe_iff
#print axioms Kasumi.FreeBoundary.Material.probe_sign
