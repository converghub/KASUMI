import transmission_particle

/-! A priori reference interval in the material coordinate; no tracking
of the exact shock location by a mesh is assumed. -/
noncomputable section
namespace Kasumi.Transmission
open Set MeasureTheory

def ray (q z x : ℝ) := if z < x then q else 0

def band (z w : ℝ) := Ioc (min z w) (max z w)

theorem band_size (z w : ℝ) : volume.real (band z w) = |z-w| := by
  rw [band,Real.volume_real_Ioc]
  rcases le_total z w with h|h
  · rw [max_eq_right h,min_eq_left h,max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h,min_eq_right h,max_eq_left (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]

theorem ray_bound (q z r w x : ℝ) :
    |ray q z x - ray r w x| ≤ |q-r| + (band z w).indicator (fun _ => |r|) x := by
  have ht : 0 ≤ (band z w).indicator (fun _ => |r|) x :=
    indicator_nonneg (fun _ _ => abs_nonneg _) _
  unfold ray
  split_ifs with hz hw hw
  · exact le_add_of_nonneg_right ht
  · have hx : x ∈ band z w := ⟨(min_le_left _ _).trans_lt hz,
      (not_lt.mp hw).trans (le_max_right _ _)⟩
    rw [indicator_of_mem hx,sub_zero]
    simpa using abs_sub_le q r (0:ℝ)
  · have hx : x ∈ band z w := ⟨(min_le_right _ _).trans_lt hw,
      (not_lt.mp hz).trans (le_max_left _ _)⟩
    rw [indicator_of_mem hx,zero_sub,abs_neg]
    exact le_add_of_nonneg_left (abs_nonneg _)
  · simpa using add_nonneg (abs_nonneg (q-r)) ht

structure Controls (a b : ℝ) (f : ℝ → ℝ) (D : ℝ) : Prop where
  finite : IntegrableOn f (Ioc a b)
  error : (∫ x in Ioc a b, |f x|) ≤ D

variable {a b c d : ℝ} {f g : ℝ → ℝ}

theorem add_error (h : Controls a b f c) (k : Controls a b g d) :
    Controls a b (fun x => f x + g x) (c+d) := by
  refine ⟨h.finite.add k.finite,?_⟩
  have hf := h.finite.integrable
  have hg := k.finite.integrable
  exact (integral_mono (hf.add hg).abs (hf.abs.add hg.abs)
    (show (fun x => |f x + g x|) ≤ (fun x => |f x| + |g x|) from
      fun x => abs_add_le _ _)).trans (by
        simp only [Pi.add_apply,integral_add hf.abs hg.abs]
        exact add_le_add h.error k.error)

theorem ray_finite (a b q z : ℝ) : IntegrableOn (ray q z) (Ioc a b) := by
  have hf : IntegrableOn (fun _ : ℝ => q) (Ioc a b) := by simp [integrableOn_const]
  have he : ray q z = (Ioi z).indicator (fun _ => q) := by
    funext x
    simp [ray,indicator]
  rw [he]
  exact hf.integrable.indicator measurableSet_Ioi

theorem step_error (hab : a ≤ b) (q z r w : ℝ) :
    Controls a b (fun x => ray q z x - ray r w x) ((b-a)*|q-r| + |r| * |z-w|) := by
  have hf := (ray_finite a b q z).sub (ray_finite a b r w)
  have hi : IntegrableOn (fun _ : ℝ => |q-r|) (Ioc a b) := by simp [integrableOn_const]
  let u := (band z w).indicator (fun _ => |r|)
  have hm : MeasurableSet (band z w) := measurableSet_Ioc
  have hu : Integrable u volume := by
    have hh : IntegrableOn (fun _ : ℝ => |r|) (band z w) := by simp [band,integrableOn_const]
    exact hh.integrable_indicator hm
  have hb : (∫ x in Ioc a b, u x) ≤ |r| * |z-w| := by
    refine (integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => abs_nonneg _) _) hu).trans ?_
    rw [integral_indicator hm,setIntegral_const,band_size,smul_eq_mul,mul_comm]
  refine ⟨hf,?_⟩
  refine (integral_mono hf.abs (hi.integrable.add (hu.integrableOn (s := Ioc a b)))
    (show (fun x => |ray q z x - ray r w x|) ≤ (fun x => |q-r| + u x) from
      ray_bound q z r w)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi.integrable hu.integrableOn,setIntegral_const,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hab),smul_eq_mul]
  exact add_le_add le_rfl hb

/-- A common spatial L¹ error controls the displacement from an anchor
at any two labels. -/
theorem primitive_control (h : Controls a b f c) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |∫ z in x..y, f z| ≤ c := by
  have hh {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      |∫ z in u..v, f z| ≤ c := by
    rw [intervalIntegral.integral_of_le huv]
    exact abs_integral_le_integral_abs.trans ((setIntegral_mono_set
      h.finite.integrable.abs (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
      (Filter.Eventually.of_forall (Ioc_subset_Ioc hu.1 hv.2))).trans h.error)
  rcases le_total x y with hxy|hyx
  · exact hh hx hy hxy
  · rw [intervalIntegral.integral_symm,abs_neg]
    exact hh hy hx hyx

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.band_size
#print axioms Kasumi.Transmission.ray_bound
#print axioms Kasumi.Transmission.add_error
#print axioms Kasumi.Transmission.ray_finite
#print axioms Kasumi.Transmission.step_error
#print axioms Kasumi.Transmission.primitive_control
