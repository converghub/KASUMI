import ImpactLayer

/-! Space-time wedges between two affine graphs over a unit transverse square.
The bulk integral is Lebesgue measure on the physical set. The change of
variables is proved on each normal fibre, including degenerate intervals. -/
noncomputable section
namespace Kasumi.Impact.Wedge
open Coupled MeasureTheory

structure Line where
  x : ℝ
  s : ℝ

def pos (L : Line) (t : ℝ) := L.x + L.s * t
def Ordered (a b : ℝ) (l r : Line) : Prop := ∀ t ∈ Set.Icc a b, pos l t ≤ pos r t
def width (l r : Line) (t : ℝ) := pos r t - pos l t

def region (a b : ℝ) (l r : Line) : Set X :=
  {z | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc (pos l (z 0)) (pos r (z 0)) ∧
    z 2 ∈ Set.Icc 0 1 ∧ z 3 ∈ Set.Icc 0 1}

def bulk (a b : ℝ) (l r : Line) (f : Scalar) := ∫ z in region a b l r, f z

def reference (a b : ℝ) : Set X := Set.Icc ![a,0,0,0] ![b,1,1,1]
def footprint (a b : ℝ) : Set Vec := Set.Icc ![a,0,0] ![b,1,1]

def chart (l r : Line) (z : X) : X :=
  ![z 0, pos l (z 0) + width l r (z 0) * z 1, z 2, z 3]

variable {a b : ℝ} {l r : Line} {f : Scalar}

theorem reference_iff (z : X) :
    z ∈ reference a b ↔ z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc 0 1 ∧
      z 2 ∈ Set.Icc 0 1 ∧ z 3 ∈ Set.Icc 0 1 := by
  constructor
  · rintro ⟨u,v⟩
    exact ⟨⟨u 0,v 0⟩,⟨u 1,v 1⟩,⟨u 2,v 2⟩,⟨u 3,v 3⟩⟩
  rintro ⟨u,v,w,x⟩
  constructor <;> intro i <;> fin_cases i
  · exact u.1
  · exact v.1
  · exact w.1
  · exact x.1
  · exact u.2
  · exact v.2
  · exact w.2
  · exact x.2

theorem footprint_iff (y : Vec) :
    y ∈ footprint a b ↔ y 0 ∈ Set.Icc a b ∧ y 1 ∈ Set.Icc 0 1 ∧ y 2 ∈ Set.Icc 0 1 := by
  constructor
  · rintro ⟨u,v⟩
    exact ⟨⟨u 0,v 0⟩,⟨u 1,v 1⟩,⟨u 2,v 2⟩⟩
  rintro ⟨u,v,w⟩
  constructor <;> intro i <;> fin_cases i
  · exact u.1
  · exact v.1
  · exact w.1
  · exact u.2
  · exact v.2
  · exact w.2

theorem chart_cont (l r : Line) : Continuous (chart l r) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · change Continuous (fun z : X => pos l (z 0) + width l r (z 0) * z 1)
    unfold width pos
    fun_prop
  · exact continuous_apply 2
  · exact continuous_apply 3

theorem fibre_coord {u v x : ℝ} (h : x ∈ Set.Icc u v) :
    ∃ y ∈ Set.Icc (0 : ℝ) 1, u + (v-u)*y = x := by
  rcases (h.1.trans h.2).eq_or_lt with he|he
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [mul_zero,add_zero]; exact h.1.antisymm (h.2.trans he.ge)⟩
  have d := sub_pos.mpr he
  exact ⟨(x-u)/(v-u),⟨div_nonneg (sub_nonneg.mpr h.1) d.le,
    (div_le_one d).mpr (sub_le_sub_right h.2 u)⟩,
    by rw [mul_div_cancel₀ _ d.ne',add_sub_cancel]⟩

theorem chart_image (ho : Ordered a b l r) :
    chart l r '' reference a b = region a b l r := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨ht,hx,h₂,h₃⟩ := (reference_iff w).mp hw
    have d : 0 ≤ width l r (w 0) := sub_nonneg.mpr (ho _ ht)
    refine ⟨ht,⟨le_add_of_nonneg_right (mul_nonneg d hx.1),?_⟩,h₂,h₃⟩
    change pos l (w 0) + width l r (w 0) * w 1 ≤ pos r (w 0)
    have h := mul_le_of_le_one_right d hx.2
    unfold width at *
    linarith only [h]
  rintro ⟨ht,hx,h₂,h₃⟩
  obtain ⟨u,hu,he⟩ := fibre_coord hx
  refine ⟨![z 0,u,z 2,z 3],(reference_iff _).mpr ⟨ht,hu,h₂,h₃⟩,?_⟩
  funext i
  fin_cases i
  · rfl
  · exact he
  · rfl
  · rfl

theorem region_compact (ho : Ordered a b l r) : IsCompact (region a b l r) := by
  rw [←chart_image ho]
  exact isCompact_Icc.image (chart_cont l r)

theorem join_mem (y : Vec) (x : ℝ) :
    ![y 0,x,y 1,y 2] ∈ region a b l r ↔
      y ∈ footprint a b ∧ x ∈ Set.Icc (pos l (y 0)) (pos r (y 0)) := by
  rw [footprint_iff]
  change (_ ∧ _ ∧ _ ∧ _) ↔ _
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem fibres (ho : Ordered a b l r) (hf : Continuous f) :
    bulk a b l r f = ∫ y in footprint a b,
      ∫ x in Set.Icc (pos l (y 0)) (pos r (y 0)), f ![y 0,x,y 1,y 2] := by
  classical
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Slot => ℝ) 1).symm
  have ep : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Slot => ℝ) 1).symm _
  have ev (x : ℝ) (y : Vec) : e (x,y) = ![y 0,x,y 1,y 2] := by
    funext i
    fin_cases i <;> rfl
  let g := (region a b l r).indicator f
  have hs := (region_compact ho).measurableSet
  have hg : Integrable g volume := (integrable_indicator_iff hs).mpr
    (hf.continuousOn.integrableOn_compact (region_compact ho))
  have hi : Integrable (g ∘ e) ((volume : Measure ℝ).prod (volume : Measure Vec)) :=
    (ep.integrable_comp_emb e.measurableEmbedding).mpr hg
  have h (y : Vec) : (∫ x : ℝ, g (e (x,y))) =
      (footprint a b).indicator (fun v : Vec =>
        ∫ x in Set.Icc (pos l (v 0)) (pos r (v 0)), f ![v 0,x,v 1,v 2]) y := by
    simp_rw [ev]
    by_cases hy : y ∈ footprint a b
    · rw [Set.indicator_of_mem hy,←integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      simp only [g,Set.indicator_apply,join_mem,hy,true_and]
    · simp [g,Set.indicator_apply,join_mem,hy]
  unfold bulk
  rw [←integral_indicator hs,←ep.integral_comp e.measurableEmbedding]
  change (∫ p : ℝ × Vec, (g ∘ e) p ∂(volume.prod volume)) = _
  rw [integral_prod_symm _ hi]
  simp only [Function.comp_apply,h]
  exact integral_indicator measurableSet_Icc

theorem reference_fibres (hf : Continuous f) :
    (∫ z in reference a b, f z) =
      ∫ y in footprint a b, ∫ x in Set.Icc (0 : ℝ) 1, f ![y 0,x,y 1,y 2] := by
  have ho : Ordered a b ⟨0,0⟩ ⟨1,0⟩ := fun _ _ => by simp [pos]
  have e : reference a b = region a b ⟨0,0⟩ ⟨1,0⟩ := by
    ext z
    simp [reference_iff,region,pos]
  rw [e]
  simpa only [bulk,pos,zero_mul,add_zero] using fibres ho hf

/-- No division by the width in the collapsed case. -/
theorem fibre_integral (g : ℝ → ℝ) {u v : ℝ} (huv : u ≤ v) :
    (∫ x in Set.Icc u v, g x) =
    ∫ x in Set.Icc (0 : ℝ) 1, (v-u) * g (u + (v-u)*x) := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le huv,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]
  rcases huv.eq_or_lt with rfl|h
  · simp
  have d := (sub_pos.mpr h).ne'
  simp_rw [add_comm u ((v-u)*_),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add g d,smul_eq_mul,mul_zero,zero_add,
    mul_one,sub_add_cancel,mul_inv_cancel_left₀ d]

theorem bulk_change (ho : Ordered a b l r) (hf : Continuous f) :
    bulk a b l r f = ∫ z in reference a b, width l r (z 0) * f (chart l r z) := by
  have h : Continuous (fun z : X => width l r (z 0)) := by unfold width pos; fun_prop
  have hh : Continuous (fun z : X => width l r (z 0) * f (chart l r z)) :=
    h.mul (hf.comp (chart_cont l r))
  rw [fibres ho hf,reference_fibres hh]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  exact fibre_integral (fun x => f ![y 0,x,y 1,y 2]) (ho _ ((footprint_iff _).mp hy).1)

end Kasumi.Impact.Wedge
#print axioms Kasumi.Impact.Wedge.reference_iff
#print axioms Kasumi.Impact.Wedge.footprint_iff
#print axioms Kasumi.Impact.Wedge.chart_cont
#print axioms Kasumi.Impact.Wedge.fibre_coord
#print axioms Kasumi.Impact.Wedge.chart_image
#print axioms Kasumi.Impact.Wedge.region_compact
#print axioms Kasumi.Impact.Wedge.join_mem
#print axioms Kasumi.Impact.Wedge.fibres
#print axioms Kasumi.Impact.Wedge.reference_fibres
#print axioms Kasumi.Impact.Wedge.fibre_integral
#print axioms Kasumi.Impact.Wedge.bulk_change
