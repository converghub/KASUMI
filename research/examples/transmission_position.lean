import transmission_field

/-! The primitive of the stretch reconstruction is the normal
placement modulo its value at one material label. -/
noncomputable section
namespace Kasumi.Transmission
open Set MeasureTheory

def primitive (c : ℝ) (k w : Row) (fs : List Front) (x : ℝ) :=
  c*x + (fs.map fun f => k f * ramp x (w f)).sum

theorem ray_integral (q z : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Ioc a b, ray q z x) = q * (ramp b z - ramp a z) := by
  have he : ray q z = (Ioi z).indicator (fun _ => q) := by
    funext x
    simp [ray,indicator]
  rw [he,setIntegral_indicator measurableSet_Ioi,Ioc_inter_Ioi,setIntegral_const,
    Real.volume_real_Ioc,smul_eq_mul,mul_comm]
  rcases le_total a z with h|h
  · simp [max_eq_right h,ramp,max_eq_right (sub_nonpos.mpr h)]
  · rw [max_eq_left h,max_eq_left (sub_nonneg.mpr hab),ramp,ramp,
      max_eq_left (sub_nonneg.mpr (h.trans hab)),max_eq_left (sub_nonneg.mpr h)]
    ring

theorem sum_integral (c : ℝ) (k w : Row) (fs : List Front) {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (field c k w fs) (Ioc a b) ∧
    (∫ x in Ioc a b, field c k w fs x) = primitive c k w fs b - primitive c k w fs a := by
  induction fs with
  | nil =>
    have he : field c k w [] = fun _ => c := by
      funext x
      simp [field,steps]
    rw [he]
    constructor
    · exact integrableOn_const.mpr (Or.inr (by simp))
    · rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul]
      simp only [primitive,List.map_nil,List.sum_nil]
      ring
  | cons f fs ih =>
    have he : field c k w (f::fs) = fun x => ray (k f) (w f) x + field c k w fs x := by
      funext x
      simp only [field,steps,List.map_cons,List.sum_cons]
      ring
    rw [he]
    have hf := (ray_finite a b (k f) (w f)).integrable
    exact ⟨hf.add ih.1,by
      rw [integral_add hf ih.1,ray_integral _ _ hab,ih.2]
      simp only [primitive,List.map_cons,List.sum_cons]
      ring⟩

theorem diff_integral (c d a b : ℝ) (h z k w : Row) (fs : List Front) :
    (∫ x in a..b, field c h z fs x - field d k w fs x) =
      (primitive c h z fs b - primitive c h z fs a) -
      (primitive d k w fs b - primitive d k w fs a) := by
  have hh {x y : ℝ} (he : x ≤ y) :
      (∫ i in x..y, field c h z fs i - field d k w fs i) =
      (primitive c h z fs y - primitive c h z fs x) -
      (primitive d k w fs y - primitive d k w fs x) := by
    obtain ⟨hf,hf'⟩ := sum_integral c h z fs he
    obtain ⟨hg,hg'⟩ := sum_integral d k w fs he
    rw [intervalIntegral.integral_of_le he,integral_sub hf hg,hf',hg']
  rcases le_total a b with h₁|h₁
  · exact hh h₁
  · rw [intervalIntegral.integral_symm,hh h₁]
    ring

theorem placement_bound {fs : List Front} {l r : Trace} {t z a b c A R ε x y offset : ℝ}
    (hc : joined l r fs) (ho : ordered t z fs)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (k w : Row)
    (hg : Controls a b (fun i => stretch (atLabel t i l fs) - field c k w fs i) R)
    (ha : |place l fs t y + offset - A| ≤ ε) :
    |place l fs t x + offset - (A + primitive c k w fs x - primitive c k w fs y)| ≤ ε + R := by
  have he := primitive_control hg hy hx
  simp only [field_exact hc ho stretch,diff_integral] at he
  have hh : place l fs t x + offset - (A + primitive c k w fs x - primitive c k w fs y) =
      (place l fs t y + offset - A) +
      ((primitive (stretch l) (levels stretch) (locations t) fs x -
        primitive (stretch l) (levels stretch) (locations t) fs y) -
        (primitive c k w fs x - primitive c k w fs y)) := by
    simp only [place,weighted,primitive,levels,locations]
    ring
  rw [hh]
  exact (abs_add_le _ _).trans (add_le_add ha he)

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.ray_integral
#print axioms Kasumi.Transmission.sum_integral
#print axioms Kasumi.Transmission.diff_integral
#print axioms Kasumi.Transmission.placement_bound
