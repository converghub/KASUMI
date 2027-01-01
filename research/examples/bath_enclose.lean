import bath_tube

/-! A single interval update for a whole slab. The outgoing trace
at any time is propagated from the final cell. Interior cell averages
are never used in place of bounds over the entire starting cell. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory Kasumi.Antiplane

variable {b s h x d a c l r : ℝ} {u F : Flow} {i : Idx}

theorem shorten_source (hd : 0 ≤ d) (hh : d ≤ h) :
    Icc (d*a) (d*c) ⊆ Icc (min 0 (h*a)) (max 0 (h*c)) := by
  intro w hw
  constructor
  · rcases le_total 0 a with ha|ha
    · exact (min_le_left _ _).trans ((mul_nonneg hd ha).trans hw.1)
    · exact (min_le_right _ _).trans ((mul_le_mul_of_nonpos_right hh ha).trans hw.1)
  · rcases le_total 0 c with hc|hc
    · exact (hw.2.trans (mul_le_mul_of_nonneg_right hh hc)).trans (le_max_right _ _)
    · exact (hw.2.trans (mul_nonpos_of_nonneg_of_nonpos hd hc)).trans (le_max_left _ _)

theorem advance_node (ray : RaySystem b u F) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (ht : s+h ≤ 1) (hx : 0 ≤ x) (hy : x+h ≤ 1)
    (init : u i s x ∈ Icc l r) (src : rectAt F i s x h a c) :
    u i (s+h) (x+h) ∈ Icc (l+h*a) (r+h*c) := by
  have h₁ := segment_bound (a := a) (c := c) ray i hs hx hh ht hy
    (fun z hz => src (s+z) ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
      (x+z) ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)
  exact ⟨by linarith only [init.1,h₁.1],by linarith only [init.2,h₁.2]⟩

theorem advance_cell (ray : RaySystem b u F) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (ht : s+h ≤ 1) (hx : h ≤ x) (hy : x+h ≤ 1)
    (init : cellAt u i s (x-h) h l r) {a₀ c₀ a₁ c₁ : ℝ}
    (prev : rectAt F i s (x-h) h a₀ c₀) (cur : rectAt F i s x h a₁ c₁) :
    cellAt u i (s+h) x h (l+h*(min a₀ a₁)) (r+h*(max c₀ c₁)) := by
  intro y hb
  have hi := init (y-h) ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  have hs' : rectAt F i s (y-h) h (min a₀ a₁) (max c₀ c₁) := by
    intro t h₁ z h₂
    rcases le_total z x with h₃|h₃
    · exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
        (prev t h₁ z ⟨by linarith only [hb.1,h₂.1],by linarith only [h₃]⟩)
    · exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)
        (cur t h₁ z ⟨h₃,by linarith only [hb.2,h₂.2]⟩)
  simpa only [sub_add_cancel] using advance_node ray hs hh ht
    (sub_nonneg.mpr (hx.trans hb.1)) (by linarith only [hb.2,hy]) hi hs'

theorem advance_outlet (ray : RaySystem b u F) (hs : 0 ≤ s) (ht : s+h ≤ 1)
    (init : cellAt u i s (1-h) h l r) (src : rectAt F i s (1-h) h a c) :
    ∀ t ∈ Icc s (s+h), trace u t i ∈ Icc (l+min 0 (h*a)) (r+max 0 (h*c)) := by
  intro t hb
  have hd : 0 ≤ t-s := sub_nonneg.mpr hb.1
  have hh : t-s ≤ h := by linarith only [hb.2]
  have hx : 0 ≤ 1-(t-s) := by linarith
  have hi := init (1-(t-s)) ⟨by linarith only [hh],by linarith only [hd]⟩
  have hv := shorten_source hd hh (segment_bound (a := a) (c := c)
    ray i hs hx hd (by linarith) (by linarith) (fun z hz =>
    src (s+z) ⟨by linarith only [hz.1],by linarith only [hz.2,hh]⟩ (1-(t-s)+z)
      ⟨by linarith only [hh,hz.1],by linarith only [hz.2]⟩))
  rw [add_sub_cancel,sub_add_cancel] at hv
  unfold trace
  exact ⟨by linarith only [hi.1,hv.1],by linarith only [hi.2,hv.2]⟩

theorem advance_scatter (ray : RaySystem b u F) (hb : b ∈ slab) {t : ℝ}
    (ht : t ∈ slab) {left right : Values}
    (h : ∀ j, trace u t j ∈ Icc (left j) (right j)) (i : Idx) :
    u i t 0 ∈ Icc (scatter b left i) (scatter b right i) := by
  rw [ray.boundary t ht i]
  exact ⟨scatter_mono hb (show left ≤ trace u t from fun j => (h j).1) i,
         scatter_mono hb (show trace u t ≤ right from fun j => (h j).2) i⟩

theorem advance_inlet (ray : RaySystem b u F) (hb : b ∈ slab)
    (hs : 0 ≤ s) (ht : s+h ≤ 1) {left right : Values}
    (hexit : ∀ t ∈ Icc s (s+h), ∀ j, trace u t j ∈ Icc (left j) (right j))
    (src : rectAt F i s 0 h a c) :
    cellAt u i (s+h) 0 h (scatter b left i + min 0 (h*a))
      (scatter b right i + max 0 (h*c)) := by
  intro y hy
  rw [zero_add] at hy
  have hd : s+h-y ∈ Icc s (s+h) :=
    ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have hi := advance_scatter ray hb ⟨hs.trans hd.1,hd.2.trans ht⟩ (hexit _ hd) i
  have hv := shorten_source hy.1 hy.2
    (segment_bound (a := a) (c := c) ray i (hs.trans hd.1)
      (x := 0) le_rfl hy.1 (by linarith) (by linarith only [hs,ht,hy.2])
      (fun z hz => src (s+h-y+z)
        ⟨by linarith only [hd.1,hz.1],by linarith only [hz.2]⟩
        (0+z) ⟨by linarith only [hz.1],by linarith only [hz.2,hy.2]⟩))
  rw [sub_add_cancel,zero_add] at hv
  exact ⟨by linarith only [hi.1,hv.1],by linarith only [hi.2,hv.2]⟩

/-- Refine every intermediate time using source intervals already
validated on the larger rectangles. -/
theorem refine_cell (ray : RaySystem b u F) (hs : 0 ≤ s)
    (ht : s+h ≤ 1) (hx : h ≤ x) (hy : x+h ≤ 1)
    {l₀ r₀ l₁ r₁ a₀ c₀ a₁ c₁ : ℝ}
    (prev : cellAt u i s (x-h) h l₀ r₀) (cur : cellAt u i s x h l₁ r₁)
    (src₀ : rectAt F i s (x-h) h a₀ c₀) (src₁ : rectAt F i s x h a₁ c₁) :
    rectAt u i s x h
      (min l₀ l₁ + min (min 0 (h*a₀)) (min 0 (h*a₁)))
      (max r₀ r₁ + max (max 0 (h*c₀)) (max 0 (h*c₁))) := by
  intro t ht₁ y hy₁
  have hd : 0 ≤ t-s := sub_nonneg.mpr ht₁.1
  have hd' : t-s ≤ h := by linarith only [ht₁.2]
  have hh : 0 ≤ h := hd.trans hd'
  have hl : x-h ≤ y-(t-s) := by linarith only [hy₁.1,hd']
  have hr : y-(t-s) ≤ x+h := by linarith only [hy₁.2,hd]
  have hi : u i s (y-(t-s)) ∈ Icc (min l₀ l₁) (max r₀ r₁) := by
    rcases le_total (y-(t-s)) x with hp|hp
    · exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
        (prev _ ⟨hl,by linarith only [hp]⟩)
    · exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) (cur _ ⟨hp,hr⟩)
  have hw : ∀ z ∈ Icc 0 (t-s), F i (s+z) (y-(t-s)+z) ∈ Icc (min a₀ a₁) (max c₀ c₁) := by
    intro z hz
    have tz : s+z ∈ Icc s (s+h) :=
      ⟨by linarith only [hz.1],by linarith only [hz.2,hd']⟩
    rcases le_total (y-(t-s)+z) x with hp|hp
    · exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
        (src₀ _ tz _ ⟨by linarith only [hl,hz.1],by linarith only [hp]⟩)
    · exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)
        (src₁ _ tz _ ⟨hp,by linarith only [hy₁.2,hz.2]⟩)
  have hv := shorten_source hd hd' (segment_bound ray i hs
    ((sub_nonneg.mpr hx).trans hl) hd (by linarith) (by linarith only [hy₁.2,hy]) hw)
  rw [add_sub_cancel,sub_add_cancel] at hv
  have ha : min (min 0 (h*a₀)) (min 0 (h*a₁)) = min 0 (h*min a₀ a₁) := by
    rcases le_total a₀ a₁ with he|he
    · rw [min_eq_left he,min_eq_left (min_le_min le_rfl (mul_le_mul_of_nonneg_left he hh))]
    · rw [min_eq_right he,min_eq_right (min_le_min le_rfl (mul_le_mul_of_nonneg_left he hh))]
  have hc : max (max 0 (h*c₀)) (max 0 (h*c₁)) = max 0 (h*max c₀ c₁) := by
    rcases le_total c₀ c₁ with he|he
    · rw [max_eq_right he,max_eq_right (max_le_max le_rfl (mul_le_mul_of_nonneg_left he hh))]
    · rw [max_eq_left he,max_eq_left (max_le_max le_rfl (mul_le_mul_of_nonneg_left he hh))]
  rw [ha,hc]
  exact ⟨by linarith only [hi.1,hv.1],by linarith only [hi.2,hv.2]⟩

theorem refine_inlet (ray : RaySystem b u F) (hb : b ∈ slab)
    (hs : 0 ≤ s) (ht : s+h ≤ 1) {left right : Values}
    (hexit : ∀ t ∈ Icc s (s+h), ∀ j, trace u t j ∈ Icc (left j) (right j))
    (cur : cellAt u i s 0 h l r) (src : rectAt F i s 0 h a c) :
    rectAt u i s 0 h (min l (scatter b left i) + min 0 (h*a))
      (max r (scatter b right i) + max 0 (h*c)) := by
  intro t ht₁ y hy₁
  rw [zero_add] at hy₁
  have hd : 0 ≤ t-s := sub_nonneg.mpr ht₁.1
  have hd' : t-s ≤ h := by linarith only [ht₁.2]
  rcases le_total (t-s) y with hp|hp
  · have hx : 0 ≤ y-(t-s) := sub_nonneg.mpr hp
    have hi := cur _ ⟨hx,by linarith only [hy₁.2,hd]⟩
    have hv := shorten_source hd hd' (segment_bound (a := a) (c := c)
      ray i hs hx hd (by linarith) (by linarith only [hy₁.2,hs,ht]) (fun z hz =>
        src _ ⟨by linarith only [hz.1],by linarith only [hz.2,hd']⟩ _
          ⟨by linarith only [hx,hz.1],by linarith only [hy₁.2,hz.2]⟩))
    rw [add_sub_cancel,sub_add_cancel] at hv
    constructor
    · linarith only [hi.1,hv.1,min_le_left l (scatter b left i)]
    · linarith only [hi.2,hv.2,le_max_left r (scatter b right i)]
  · have hy : t-y ∈ Icc s (s+h) :=
      ⟨by linarith only [hp],by linarith only [hy₁.1,ht₁.2]⟩
    have hi := advance_scatter ray hb ⟨hs.trans hy.1,hy.2.trans ht⟩ (hexit _ hy) i
    have hv := shorten_source hy₁.1 hy₁.2
      (segment_bound (a := a) (c := c) ray i (hs.trans hy.1)
        (x := 0) le_rfl hy₁.1 (by linarith only [ht₁.2,ht]) (by linarith only [hs,ht,hy₁.2])
        (fun z hz => src _ ⟨by linarith only [hy.1,hz.1],by linarith only [hz.2,ht₁.2]⟩
        _ ⟨by linarith only [hz.1],by linarith only [hz.2,hy₁.2]⟩))
    rw [sub_add_cancel,zero_add] at hv
    constructor
    · linarith only [hi.1,hv.1,min_le_right l (scatter b left i)]
    · linarith only [hi.2,hv.2,le_max_right r (scatter b right i)]

theorem refine_boundary (ray : RaySystem b u F) (hb : b ∈ slab)
    (hs : 0 ≤ s) (ht : s+h ≤ 1) {L R A C : Values}
    (last : ∀ j, cellAt u j s (1-h) h (L j) (R j))
    (tail : ∀ j, rectAt F j s (1-h) h (A j) (C j))
    (cur : cellAt u i s 0 h l r) (src : rectAt F i s 0 h a c) :
    rectAt u i s 0 h
      (min l (scatter b (fun j => L j + min 0 (h*A j)) i) + min 0 (h*a))
      (max r (scatter b (fun j => R j + max 0 (h*C j)) i) + max 0 (h*c)) :=
  refine_inlet ray hb hs ht (fun t hh j => advance_outlet ray hs ht (last j) (tail j) t hh)
    cur src

end Kasumi.Bath
end
#print axioms Kasumi.Bath.shorten_source
#print axioms Kasumi.Bath.advance_node
#print axioms Kasumi.Bath.advance_cell
#print axioms Kasumi.Bath.advance_outlet
#print axioms Kasumi.Bath.advance_scatter
#print axioms Kasumi.Bath.advance_inlet
#print axioms Kasumi.Bath.refine_cell
#print axioms Kasumi.Bath.refine_inlet
#print axioms Kasumi.Bath.refine_boundary
