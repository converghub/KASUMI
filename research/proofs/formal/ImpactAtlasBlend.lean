import ImpactAtlasSign

/-! Blend masks on the two open pieces with the independent mask on the face.
Every point strictly on one side eventually sees exactly that side's mask. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

variable (g : Graph) (s : ℝ) (n : ℕ) (l r : Scalar)

def blend (x : X) := cut g s n x * l x + (1 - cut g s n x) * r x

theorem blend_ok (hl : Mask l) (hr : Mask r) : Mask (blend g s n l r) := by
  have h := cut_smooth g s n
  refine ⟨(h.mul hl.smooth).add ((contDiff_const.sub h).mul hr.smooth),fun x => ?_⟩
  have h₁ : 0 ≤ cut g s n x := Real.smoothTransition.nonneg _
  have h₂ : cut g s n x ≤ 1 := Real.smoothTransition.le_one _
  unfold blend
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg (sub_nonneg.mpr h₂)]
  have a := mul_le_of_le_one_right h₁ (hl.bound x)
  have b := mul_le_of_le_one_right (sub_nonneg.mpr h₂) (hr.bound x)
  linarith only [a,b]

theorem blend_off {x : X} (hx : x ∉ side g s) : blend g s n l r x = r x := by
  have h : s * level g x ≤ 0 := not_lt.mp hx
  have he : cut g s n x = 0 :=
    ramp_off ((mul_nonpos_of_nonneg_of_nonpos (scale_pos n).le h).trans zero_le_one)
  simp [blend,he]

theorem blend_on (u v : ℕ → Scalar) {x : X} (hx : x ∈ side g s) :
    ∀ᶠ m in atTop, blend g s m (u m) (v m) x = u m x := by
  have h : 0 < s * level g x := hx
  filter_upwards [(scale_lim.atTop_mul_const h).eventually (eventually_ge_atTop 2)] with m hm
  simp [blend,cut,ramp_on hm]

def blend3 (g : Graph) (l r : ℕ → Scalar) (a : ℕ → Vec → ℝ) (n : ℕ) :=
  blend g (-1) n (l n) (blend g 1 n (r n) (a n ∘ project g.n))

variable {u v : ℕ → Scalar} {a : ℕ → Vec → ℝ}

theorem blend3_ok (hu : ∀ m, Mask (u m)) (hv : ∀ m, Mask (v m))
    (ha : ∀ m, Mask (a m)) : Mask (blend3 g u v a n) :=
  blend_ok _ _ _ _ _ (hu n) (blend_ok _ _ _ _ _ (hv n)
    ⟨(ha n).smooth.comp (project_smooth g.n), fun _ => (ha n).bound _⟩)

theorem blend3_left {x : X} (hx : x ∈ side g (-1)) :
    ∀ᶠ m in atTop, blend3 g u v a m x = u m x :=
  blend_on g (-1) u (fun m => blend g 1 m (v m) (a m ∘ project g.n)) hx

theorem blend3_right {x : X} (hx : x ∈ side g 1) :
    ∀ᶠ m in atTop, blend3 g u v a m x = v m x := by
  have h : 0 < level g x := by simpa [side] using hx
  have h' : x ∉ side g (-1) := by simpa [side] using h.le
  filter_upwards [blend_on g 1 v (fun m => a m ∘ project g.n) hx] with m hm
  rw [blend3,blend_off _ _ _ _ _ h']
  exact hm

theorem blend3_face (y : Vec) : blend3 g u v a n (face g y) = a n y := by
  rw [blend3,blend_off _ _ _ _ _ (by simp [side,level_face]),
    blend_off _ _ _ _ _ (by simp [side,level_face]),Function.comp_apply,face,project_ins]

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.blend_ok
#print axioms Kasumi.Impact.Atlas.blend_off
#print axioms Kasumi.Impact.Atlas.blend_on
#print axioms Kasumi.Impact.Atlas.blend3_ok
#print axioms Kasumi.Impact.Atlas.blend3_left
#print axioms Kasumi.Impact.Atlas.blend3_right
#print axioms Kasumi.Impact.Atlas.blend3_face
