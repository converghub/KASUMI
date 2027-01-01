import shear_law

/-! Rectangle integrals for the energy identity and uniform field bounds.
The time convention throughout is the actual physical time, including
the arrival of the gas shock. -/
noncomputable section
namespace Kasumi.Antiplane
open Set MeasureTheory

def volumeWork (l r T : ℝ) (F : Field) :=
  ∫ t in (0:ℝ)..T, ∫ X in l..r, F t X

def Box (l r T : ℝ) (F : Field) :=
  ContinuousOn (Function.uncurry F) (Icc (0:ℝ) T ×ˢ Icc l r)

variable {l r T : ℝ} {F H : Field}

theorem slice (h : Box l r T F) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (F t) (Icc l r) :=
  h.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht,hx⟩)

theorem box_product (h : Box l r T F) :
    Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc l r))) := by
  rw [Measure.prod_restrict]
  exact (h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem box_time (hl : l ≤ r) (ht : 0 ≤ T) (h : Box l r T F) :
    IntervalIntegrable (fun t => ∫ X in l..r, F t X) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  simp only [intervalIntegral.integral_of_le hl]
  exact (box_product h).integral_prod_left

theorem swap_work (hl : l ≤ r) (ht : 0 ≤ T) (h : Box l r T F) :
    volumeWork l r T F = ∫ X in l..r, ∫ t in (0:ℝ)..T, F t X := by
  simp only [volumeWork,intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le ht]
  exact integral_integral_swap (box_product h)

theorem plus_work (hl : l ≤ r) (ht : 0 ≤ T) (hf : Box l r T F) (hh : Box l r T H) :
    volumeWork l r T (F+H) = volumeWork l r T F + volumeWork l r T H := by
  unfold volumeWork
  rw [← intervalIntegral.integral_add (box_time hl ht hf) (box_time hl ht hh)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t h
  exact intervalIntegral.integral_add ((slice hf h).intervalIntegrable_of_Icc hl)
    ((slice hh h).intervalIntegrable_of_Icc hl)

theorem work_eq (hl : l ≤ r) (ht : 0 ≤ T)
    (h : ∀ t ∈ Icc 0 T, ∀ X ∈ Icc l r, F t X = H t X) :
    volumeWork l r T F = volumeWork l r T H := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t ht'
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hl]
  exact h t ht'

theorem positive_work (hl : l ≤ r) (ht : 0 ≤ T)
    (h : ∀ t ∈ Icc 0 T, ∀ X ∈ Icc l r, 0 ≤ F t X) :
    0 ≤ volumeWork l r T F :=
  intervalIntegral.integral_nonneg ht fun t hh => intervalIntegral.integral_nonneg hl (h t hh)

theorem integral_error {a b e : ℝ} {f g : ℝ → ℝ} (ha : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (he : ∀ x ∈ Icc a b, |f x-g x| ≤ e) :
    |(∫ x in a..b, f x) - ∫ x in a..b, g x| ≤ (b-a)*e := by
  rw [← intervalIntegral.integral_sub hf hg]
  apply (intervalIntegral.abs_integral_le_integral_abs ha).trans
  have h := intervalIntegral.integral_mono_on ha (hf.sub hg).abs
    (intervalIntegrable_const (c := e)) he
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using h

theorem work_error {e : ℝ} (hl : l ≤ r) (ht : 0 ≤ T)
    (hf : Box l r T F) (hg : Box l r T H)
    (he : ∀ t ∈ Icc 0 T, ∀ X ∈ Icc l r, |F t X-H t X| ≤ e) :
    |volumeWork l r T F-volumeWork l r T H| ≤ T*((r-l)*e) := by
  simpa only [volumeWork,sub_zero] using integral_error ht (box_time hl ht hf)
    (box_time hl ht hg) (fun t h => integral_error hl
      ((slice hf h).intervalIntegrable_of_Icc hl) ((slice hg h).intervalIntegrable_of_Icc hl)
      (he t h))

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.slice
#print axioms Kasumi.Antiplane.box_product
#print axioms Kasumi.Antiplane.box_time
#print axioms Kasumi.Antiplane.swap_work
#print axioms Kasumi.Antiplane.plus_work
#print axioms Kasumi.Antiplane.work_eq
#print axioms Kasumi.Antiplane.positive_work
#print axioms Kasumi.Antiplane.integral_error
#print axioms Kasumi.Antiplane.work_error
