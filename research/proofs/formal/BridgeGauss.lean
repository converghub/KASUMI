import BridgeChart

/-! Apply the planar balance on each of two complementary families of
sections. Only the two normal faces carry a net flux. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum Set MeasureTheory

theorem ae_rect (a b c d : ℝ) :
    ∀ᵐ p ∂rect a b c d, p ∈ Icc a b ×ˢ Icc c d := by
  rw [rect, Measure.prod_restrict]
  exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono
    (fun _ h => prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self h)

theorem box_integrable (B : Slab) (l r : ℝ) (f : Point → ℝ)
    (h : ContinuousOn f (region B l r)) : Integrable f (box B l r) := by
  unfold box rect
  rw [Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]
  have hi := h.integrableOn_compact
    (μ := (volume.prod volume).prod (volume.prod volume))
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
  exact hi.mono_set (prod_mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

theorem face_integrable (B : Slab) (a : ℝ) (f : Point → ℝ)
    (h : ContinuousOn f (region B a a)) :
    Integrable (fun yz => ∫ t in (0:ℝ)..B.T, f ((t,a),yz)) (rect B.y0 B.y1 B.z0 B.z1) := by
  have hc : ContinuousOn (fun p : ℝ × Plane => f ((p.1,a),p.2))
      (Icc 0 B.T ×ˢ (Icc B.y0 B.y1 ×ˢ Icc B.z0 B.z1)) :=
    h.comp (((continuous_fst.prodMk (continuous_const (y := a))).prodMk continuous_snd).continuousOn)
      (fun _ hp => ⟨⟨hp.1,le_rfl,le_rfl⟩,hp.2⟩)
  have hi : Integrable (fun p : ℝ × Plane => f ((p.1,a),p.2))
      ((volume.restrict (Ioc 0 B.T)).prod (rect B.y0 B.y1 B.z0 B.z1)) := by
    rw [rect, Measure.prod_restrict, Measure.prod_restrict]
    exact (hc.integrableOn_compact (μ := volume.prod (volume.prod volume))
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
        (prod_mono Ioc_subset_Icc_self (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  simp only [intervalIntegral.integral_of_le B.orderedT]
  unfold rect at hi
  exact hi.integral_prod_right

theorem line_zero {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (h : ∀ x ∈ Icc a b, f x = 0) :
    (∫ x in a..b, f x) = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans
    intervalIntegral.integral_zero
  rw [uIcc_of_le hab]
  exact fun x hx => h x hx

theorem rect_gauss {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (U F P Q : ℝ → ℝ → ℝ)
    (hU : ∀ t ∈ Icc a b, ∀ x ∈ Icc c d, HasDerivAt (fun s => U s x) (P t x) t)
    (hF : ∀ t ∈ Icc a b, ∀ x ∈ Icc c d, HasDerivAt (F t) (Q t x) x)
    (hp : ContinuousOn (Function.uncurry P) (Icc a b ×ˢ Icc c d))
    (hq : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ Icc c d))
    (hu : ContinuousOn (Function.uncurry U) (Icc a b ×ˢ Icc c d))
    (hf : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d))
    (ha : ∀ x ∈ Icc c d, U a x = 0) (hb : ∀ x ∈ Icc c d, U b x = 0) :
    (∫ p, P p.1 p.2 + Q p.1 p.2 ∂rect a b c d) =
      (∫ t in a..b, F t d) - ∫ t in a..b, F t c := by
  have h := Rectangle.gauss hab hcd U F P Q hU hF hp hq hu hf
  rw [line_zero hcd hb, line_zero hcd ha, sub_self, zero_add,
    intervalIntegral.integral_sub (Rectangle.timeSlice hab hf (right_mem_Icc.mpr hcd))
      (Rectangle.timeSlice hab hf (left_mem_Icc.mpr hcd))] at h
  rw [h, rect]
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact integral_prod (fun p : Plane => P p.1 p.2 + Q p.1 p.2)
    ((Rectangle.rectangle_integrable hp).add (Rectangle.rectangle_integrable hq))

variable {B : Slab} {l r : ℝ} {F R : Vector}

theorem gauss_normal (hl : l ≤ r) (hc : ∀ p ∈ region B l r, Column F R p)
    (hz : ∀ p ∈ region B l r, rim B p → ∀ b, F b p = 0)
    (yz : Plane) (hyz : yz ∈ Icc B.y0 B.y1 ×ˢ Icc B.z0 B.z1) :
    (∫ tx, R none (tx,yz) + R timeX (tx,yz) ∂rect 0 B.T l r) =
      (∫ t in (0:ℝ)..B.T, F timeX ((t,r),yz)) - ∫ t in (0:ℝ)..B.T, F timeX ((t,l),yz) := by
  have cut : ∀ f : Point → ℝ, (∀ p ∈ region B l r, ContinuousAt f p) →
      ContinuousOn (fun tx => f (tx,yz)) (Icc 0 B.T ×ˢ Icc l r) :=
    fun _ h tx htx => ((h (tx,yz) ⟨htx,hyz⟩).comp (f := fun u => (u,yz))
      (continuousAt_id.prodMk (continuousAt_const (y := yz)))).continuousWithinAt
  refine rect_gauss B.orderedT hl (fun t x => F none ((t,x),yz))
    (fun t x => F timeX ((t,x),yz)) (fun t x => R none ((t,x),yz))
    (fun t x => R timeX ((t,x),yz)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun t ht x hx => (hc ((t,x),yz) ⟨⟨ht,hx⟩,hyz⟩).derivative none
  · exact fun t ht x hx => (hc ((t,x),yz) ⟨⟨ht,hx⟩,hyz⟩).derivative timeX
  · exact cut _ (fun p hp => (hc p hp).rate none)
  · exact cut _ (fun p hp => (hc p hp).rate timeX)
  · exact cut _ (fun p hp => (hc p hp).flux none)
  · exact cut _ (fun p hp => (hc p hp).flux timeX)
  · exact fun x hx => hz ((0,x),yz) ⟨⟨left_mem_Icc.mpr B.orderedT,hx⟩,hyz⟩
      (Or.inl rfl) none
  · exact fun x hx => hz ((B.T,x),yz) ⟨⟨right_mem_Icc.mpr B.orderedT,hx⟩,hyz⟩
      (Or.inr (Or.inl rfl)) none

theorem gauss_tangent (hc : ∀ p ∈ region B l r, Column F R p)
    (hz : ∀ p ∈ region B l r, rim B p → ∀ b, F b p = 0)
    (tx : Plane) (htx : tx ∈ Icc 0 B.T ×ˢ Icc l r) :
    (∫ yz, R (some 1) (tx,yz) + R (some 2) (tx,yz) ∂rect B.y0 B.y1 B.z0 B.z1) = 0 := by
  have cut : ∀ f : Point → ℝ, (∀ p ∈ region B l r, ContinuousAt f p) →
      ContinuousOn (fun yz => f (tx,yz)) (Icc B.y0 B.y1 ×ˢ Icc B.z0 B.z1) :=
    fun _ h yz hyz => ((h (tx,yz) ⟨htx,hyz⟩).comp
      ((continuousAt_const (y := tx)).prodMk continuousAt_id)).continuousWithinAt
  refine (rect_gauss B.orderedY B.orderedZ (fun y z => F (some 1) (tx,(y,z)))
    (fun y z => F (some 2) (tx,(y,z))) (fun y z => R (some 1) (tx,(y,z)))
    (fun y z => R (some 2) (tx,(y,z))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · exact fun y hy z hz' => (hc (tx,(y,z)) ⟨htx,hy,hz'⟩).derivative (some 1)
  · exact fun y hy z hz' => (hc (tx,(y,z)) ⟨htx,hy,hz'⟩).derivative (some 2)
  · exact cut _ (fun p hp => (hc p hp).rate (some 1))
  · exact cut _ (fun p hp => (hc p hp).rate (some 2))
  · exact cut _ (fun p hp => (hc p hp).flux (some 1))
  · exact cut _ (fun p hp => (hc p hp).flux (some 2))
  · exact fun z hz' => hz (tx,(B.y0,z)) ⟨htx,left_mem_Icc.mpr B.orderedY,hz'⟩
      (Or.inr (Or.inr (Or.inl rfl))) (some 1)
  · exact fun z hz' => hz (tx,(B.y1,z)) ⟨htx,right_mem_Icc.mpr B.orderedY,hz'⟩
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (some 1)
  · refine sub_eq_zero.mpr ((line_zero B.orderedY ?_).trans (line_zero B.orderedY ?_).symm)
    · exact fun y hy => hz (tx,(y,B.z1)) ⟨htx,hy,right_mem_Icc.mpr B.orderedZ⟩
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (some 2)
    · exact fun y hy => hz (tx,(y,B.z0)) ⟨htx,hy,left_mem_Icc.mpr B.orderedZ⟩
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (some 2)

theorem gauss (B : Slab) (l r : ℝ) (hl : l ≤ r) (F R : Vector)
    (hc : ∀ p ∈ region B l r, Column F R p)
    (hz : ∀ p ∈ region B l r, rim B p → ∀ b, F b p = 0) :
    (∫ p, (∑ b, R b p) ∂box B l r) = face B (F timeX) r - face B (F timeX) l := by
  letI : SFinite (rect 0 B.T l r) := by unfold rect; infer_instance
  letI : SFinite (rect B.y0 B.y1 B.z0 B.z1) := by unfold rect; infer_instance
  have hi (b c : Slot) : Integrable (fun p => R b p + R c p) (box B l r) :=
    box_integrable B l r _ fun p hp =>
      (((hc p hp).rate b).add ((hc p hp).rate c)).continuousWithinAt
  have hf (a : ℝ) (ha : a ∈ Icc l r) : ContinuousOn (F timeX) (region B a a) :=
    fun p hp => ((hc p ⟨⟨hp.1.1,Icc_subset_Icc ha.1 ha.2 hp.1.2⟩,hp.2⟩).flux
      timeX).continuousWithinAt
  have hs : (fun p => ∑ b, R b p) =
      fun p => (R none p + R timeX p) + (R (some 1) p + R (some 2) p) := by
    funext p
    simp only [Fintype.sum_option, Fin.sum_univ_three, timeX, add_assoc]
  have hn := hi none timeX
  have ht := hi (some 1) (some 2)
  rw [hs, integral_add hn ht]
  unfold box at hn ht ⊢
  rw [integral_prod_symm _ hn, integral_prod _ ht,
    integral_eq_zero_of_ae ((ae_rect 0 B.T l r).mono (gauss_tangent hc hz)), add_zero]
  unfold face
  rw [← integral_sub (face_integrable B r _ (hf r (right_mem_Icc.mpr hl)))
    (face_integrable B l _ (hf l (left_mem_Icc.mpr hl)))]
  exact integral_congr_ae ((ae_rect B.y0 B.y1 B.z0 B.z1).mono (gauss_normal hl hc hz))

end Kasumi.Bridge
#print axioms Kasumi.Bridge.ae_rect
#print axioms Kasumi.Bridge.box_integrable
#print axioms Kasumi.Bridge.face_integrable
#print axioms Kasumi.Bridge.line_zero
#print axioms Kasumi.Bridge.rect_gauss
#print axioms Kasumi.Bridge.gauss_normal
#print axioms Kasumi.Bridge.gauss_tangent
#print axioms Kasumi.Bridge.gauss
