import FanGate

/-! On every actual smooth piece the second signal is either zero or separated by at least 11/6. Perturbing that signal by up to 1/3 cannot alter the selector. -/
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
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

def Regular (a : Range) (v : ℝ × ℝ) :=
  v.1 ∈ Icc 0 (guard a) ∧ (v.2=0 ∨ 11/6 ≤ |v.2|)
def noise (v w : ℝ × ℝ) (e : ℝ) := |w.1-v.1| ≤ e ∧ |w.2-v.2| ≤ 1/3

theorem selector_stable {v w : ℝ × ℝ} (hv : Regular a v) (hw : |w.2-v.2| ≤ 1/3) :
    selector w.2=selector v.2 := by
  rcases hv.2 with he|he
  · rw [he,sub_zero] at hw
    rw [he,quiet_selector (by linarith only [hw] : |w.2| ≤ 1/2),quiet_selector (by norm_num)]
  have hg := abs_sub_abs_le_abs_sub v.2 w.2
  rw [abs_sub_comm v.2 w.2] at hg
  rw [strong_selector (by linarith only [he,hw,hg] : 3/2 ≤ |w.2|),
    strong_selector (by linarith only [he] : 3/2 ≤ |v.2|)]

include h
theorem gradient_exact (x : ℝ) : grad a p x=4*(p+1)/(p+3)/mark a p x := by
  have hp := sub_pos.mpr (strong h)
  have hz := Buried.positive h
  rw [grad,←mul_div_assoc,←mul_div_assoc,compressed]
  congr 1
  rw [show jump p=(p+1)/(2*(p-1)) by
    rw [eq_div_iff (by positivity)]
    linear_combination jump_id h]
  field_simp
  ring

include ht
theorem gradient_large {x : ℝ} (hx : x ∈ Icc 0 (core a p t)) :
    11/6 ≤ grad a p x := by
  have hp := Buried.positive h
  have he : mark a p x ≤ span t := by
    rw [←mark_shock h,mark,mark]
    exact add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx.2 (rho_post (strong h)).le) (sub_pos.mpr (strong h)).le) _
  have hv : mark a p x ≤ 33/32 := by
    unfold span at he
    linarith only [he,ht.2,window_lt a]
  rw [gradient_exact h,le_div_iff₀ (by linarith only [mark_pos h hx.1])]
  have hs : 2 ≤ 4*(p+1)/(p+3) := (le_div_iff₀ (by positivity)).mpr
    (by linarith only [strong h])
  linarith only [hv,hs]

include hr
theorem central_selector (ha : α ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 (core a p t)) :
    let v := readings D B z α (middle h α r) t (r*x)
    Regular a v ∧ selector v.2=1 := by
  have he : r*(r*x)=x := by rw [←mul_assoc,←sq,hr,one_mul]
  have hs := gradient_large h ht hx
  have hj : |r|=1 := by simpa [hr] using (sqrt_sq_eq_abs r).symm
  have hu : 11/6 ≤ |grad a p x*r| := by
    rw [abs_mul,hj,mul_one]
    exact hs.trans (le_abs_self _)
  simp only [core_read h ht D B z α r hr ha (r*x) (he.symm ▸ hx.1 : 0 ≤ r*(r*x)),he]
  exact ⟨⟨⟨(rho_post (strong h)).le,by linarith only [Buried.spare h,guard_pos a]⟩,
    Or.inr hu⟩,strong_selector (by linarith only [hu])⟩

theorem quiet_readings (ha : α ≠ 0) (x : ℝ) :
    Regular a (readings D B z α (inlet h α r) t x) ∧
    Regular a (readings D B z α (buffer a p α r) t x) ∧
    Regular a (readings D B z α (outerLayer r) t x) := by
  rw [inlet_read h ht _ _ _ _ _ hr ha,buffer_read h ht _ _ _ _ _ hr ha,
    outer_read ht _ _ _ _ _ hr]
  have hv : upstream p ≤ guard a := by
    linarith only [Buried.compression (strong h),Buried.spare h,guard_pos a]
  exact ⟨⟨⟨(rho_pre (strong h)).le,hv⟩,Or.inl rfl⟩,⟨⟨(guard_pos a).le,le_rfl⟩,Or.inl rfl⟩,
    ⟨⟨le_rfl,(guard_pos a).le⟩,Or.inl rfl⟩⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.selector_stable
#print axioms Kasumi.Fan.gradient_exact
#print axioms Kasumi.Fan.gradient_large
#print axioms Kasumi.Fan.central_selector
#print axioms Kasumi.Fan.quiet_readings
