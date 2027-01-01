import bath_paths
import bath_strip

/-! Enclosures for a directed unit-speed characteristic over a time
step of one cell width. The forcing is arbitrary, including the
forcing in a difference equation. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory Kasumi.Antiplane

structure RaySystem (b : ℝ) (u F : Flow) : Prop where
  cont : ∀ i, Box 0 1 1 (F i)
  boundary : ∀ t ∈ slab, ∀ i, u i t 0 = scatter b (trace u t) i
  along : ∀ i, Along (u i) (F i)

variable {b s h x d m a c : ℝ} {u F : Flow}

theorem scatter_mono (hb : b ∈ slab) : Monotone (scatter b) := by
  intro l r hr i
  have hm {p : ℝ} (hp : p ∈ slab) (j k : Idx) :
      turn p (l j) (l k) ≤ turn p (r j) (r k) :=
    add_le_add (mul_le_mul_of_nonneg_left (hr j) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (hr k) hp.1)
  have half : (1/2:ℝ) ∈ slab := by norm_num [slab]
  fin_cases i
  · exact hr 1
  · exact hm half 0 3
  · exact hm half 3 0
  · exact hm hb 2 5
  · exact hm hb 5 2
  · exact hr 4

theorem scatter_shift (b : ℝ) (l : Values) (d : ℝ) (i : Idx) :
    scatter b (fun j => l j + d) i = scatter b l i + d := by
  fin_cases i <;> norm_num [scatter,turn] <;> ring

theorem segment_bound (r : RaySystem b u F) (i : Idx)
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hd : 0 ≤ d) (ht : s+d ≤ 1) (hy : x+d ≤ 1)
    (hF : ∀ z ∈ Icc 0 d, F i (s+z) (x+z) ∈ Icc a c) :
    u i (s+d) (x+d) - u i s x ∈ Icc (d*a) (d*c) := by
  have ts : s ∈ slab := ⟨hs,by linarith⟩
  have tx : x ∈ slab := ⟨hx,by linarith⟩
  have td : d ∈ slab := ⟨hd,by linarith⟩
  rw [r.along i s ts x tx d td ht hy]
  have hi := (ray_slice (r.cont i) ts tx ht hy).intervalIntegrable_of_Icc
    (μ := volume) hd
  constructor
  · simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using
      intervalIntegral.integral_mono_on hd (intervalIntegrable_const (c := a)) hi
        (fun z hz => (hF z hz).1)
  · simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using
      intervalIntegral.integral_mono_on hd hi (intervalIntegrable_const (c := c))
        (fun z hz => (hF z hz).2)

theorem segment_margin (r : RaySystem b u F) (hF : Controlled F m) (i : Idx)
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hd : 0 ≤ d) (ht : s+d ≤ 1) (hy : x+d ≤ 1) :
    u i (s+d) (x+d) - u i s x ∈ Icc (-(d*m)) (d*m) := by
  rw [← mul_neg]
  exact segment_bound r i hs hx hd ht hy fun z hz =>
    abs_le.mp (hF i _ ⟨add_nonneg hs hz.1,by linarith only [ht,hz.2]⟩ _
      ⟨add_nonneg hx hz.1,by linarith only [hy,hz.2]⟩)

theorem outlet_margin (r : RaySystem b u F) (hF : Controlled F m)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (ht : s+d ≤ 1) (i : Idx) :
    trace u (s+d) i - u i s (1-d) ∈ Icc (-(d*m)) (d*m) := by
  have he := segment_margin (x := 1-d) r hF i hs (by linarith) hd ht (by linarith)
  simpa only [sub_add_cancel] using he

theorem inlet_margin (r : RaySystem b u F) (hb : b ∈ slab) (hF : Controlled F m)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (ht : s+d ≤ 1) (i : Idx) :
    |u i (s+d) 0 - scatter b (fun j => u j s (1-d)) i| ≤ d*m := by
  rw [r.boundary _ ⟨add_nonneg hs hd,ht⟩ i]
  exact scatter_near hb (fun j => abs_le.mpr (outlet_margin r hF hs hd ht j)) i

theorem tube_forward (r : RaySystem b u F) (hF : Controlled F m)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (ht : s+d ≤ 1)
    (hx' : d ≤ x) (hy : x ≤ 1) (i : Idx) :
    |u i (s+d) x - u i s (x-d)| ≤ d*m := by
  have he := segment_margin (x := x-d) r hF i hs (sub_nonneg.mpr hx') hd ht (by linarith)
  rw [sub_add_cancel] at he
  exact abs_le.mpr he

theorem tube_turn (r : RaySystem b u F) (hb : b ∈ slab) (hF : Controlled F m)
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hx' : x ≤ d) (ht : s+d ≤ 1) (i : Idx) :
    |u i (s+d) x - scatter b (fun j => u j s (1-(d-x))) i| ≤ d*m := by
  have h₁ := abs_le.mp (inlet_margin (d := d-x) r hb hF hs (by linarith)
    (by linarith) i)
  have h₂ := segment_margin (x := 0) (s := s+(d-x)) (d := x) r hF i
    (by linarith) le_rfl hx (by linarith) (by linarith)
  rw [show s+(d-x)+x = s+d by ring,zero_add] at h₂
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1],by linarith only [h₁.2,h₂.2]⟩

def cellAt (u : Flow) (i : Idx) (s x h l r : ℝ) :=
  ∀ y ∈ Icc x (x+h), u i s y ∈ Icc l r

def rectAt (F : Flow) (i : Idx) (s x h l r : ℝ) :=
  ∀ t ∈ Icc s (s+h), ∀ y ∈ Icc x (x+h), F i t y ∈ Icc l r

theorem tube_cell (r : RaySystem b u F) (hF : Controlled F m) (hm : 0 ≤ m)
    (hs : 0 ≤ s) (ht : s+h ≤ 1) (hx : h ≤ x) (hy : x+h ≤ 1)
    {i : Idx} {l₀ r₀ l₁ r₁ : ℝ}
    (prev : cellAt u i s (x-h) h l₀ r₀) (cur : cellAt u i s x h l₁ r₁) :
    rectAt u i s x h (min l₀ l₁ - h*m) (max r₀ r₁ + h*m) := by
  intro t h₁ y h₂
  have hv := abs_le.mp (tube_forward (d := t-s) (x := y) r hF hs
    (by linarith only [h₁.1]) (by linarith only [h₁.2,ht])
    (by linarith only [hx,h₁.2,h₂.1]) (h₂.2.trans hy) i)
  rw [add_sub_cancel] at hv
  have hm' := mul_le_mul_of_nonneg_right (show t-s ≤ h by linarith only [h₁.2]) hm
  rcases le_total (y-(t-s)) x with h₃|h₃
  · have hp := prev (y-(t-s)) ⟨by linarith only [h₁.2,h₂.1],by linarith only [h₃]⟩
    constructor
    · linarith only [hv.1,hm',hp.1,min_le_left l₀ l₁]
    · linarith only [hv.2,hm',hp.2,le_max_left r₀ r₁]
  · have hp := cur (y-(t-s)) ⟨h₃,by linarith only [h₁.1,h₂.2]⟩
    constructor
    · linarith only [hv.1,hm',hp.1,min_le_right l₀ l₁]
    · linarith only [hv.2,hm',hp.2,le_max_right r₀ r₁]

theorem tube_inlet (r : RaySystem b u F) (hb : b ∈ slab)
    (hF : Controlled F m) (hm : 0 ≤ m) (hs : 0 ≤ s) (ht : s+h ≤ 1)
    {i : Idx} {l r' : Values} {l₁ r₁ : ℝ}
    (last : ∀ j, cellAt u j s (1-h) h (l j) (r' j)) (cur : cellAt u i s 0 h l₁ r₁) :
    rectAt u i s 0 h (min (scatter b l i) l₁ - h*m) (max (scatter b r' i) r₁ + h*m) := by
  intro t h₁ y h₂
  rw [zero_add] at h₂
  have hm' := mul_le_mul_of_nonneg_right (show t-s ≤ h by linarith only [h₁.2]) hm
  rcases le_total (t-s) y with h₃|h₃
  · have hv := abs_le.mp (tube_forward (d := t-s) (x := y) r hF hs
      (by linarith only [h₁.1]) (by linarith only [h₁.2,ht]) h₃
      (by linarith only [h₂.2,hs,ht]) i)
    rw [add_sub_cancel] at hv
    have hp := cur (y-(t-s)) ⟨by linarith only [h₃],by linarith only [h₁.1,h₂.2]⟩
    constructor
    · linarith only [hv.1,hm',hp.1,min_le_right (scatter b l i) l₁]
    · linarith only [hv.2,hm',hp.2,le_max_right (scatter b r' i) r₁]
  · have hv := abs_le.mp (tube_turn (d := t-s) (x := y) r hb hF hs
      h₂.1 h₃ (by linarith only [ht,h₁.2]) i)
    rw [add_sub_cancel] at hv
    let w : Values := fun j => u j s (1-(t-s-y))
    have hp (j : Idx) : w j ∈ Icc (l j) (r' j) :=
      last j _ ⟨by linarith only [h₁.2,h₂.1],by linarith only [h₃]⟩
    have h₄ : scatter b l ≤ scatter b w := scatter_mono hb (fun j => (hp j).1)
    have h₅ : scatter b w ≤ scatter b r' := scatter_mono hb (fun j => (hp j).2)
    constructor
    · linarith only [hv.1,hm',h₄ i,min_le_left (scatter b l i) l₁]
    · linarith only [hv.2,hm',h₅ i,le_max_left (scatter b r' i) r₁]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.scatter_mono
#print axioms Kasumi.Bath.scatter_shift
#print axioms Kasumi.Bath.segment_bound
#print axioms Kasumi.Bath.segment_margin
#print axioms Kasumi.Bath.outlet_margin
#print axioms Kasumi.Bath.inlet_margin
#print axioms Kasumi.Bath.tube_forward
#print axioms Kasumi.Bath.tube_turn
#print axioms Kasumi.Bath.tube_cell
#print axioms Kasumi.Bath.tube_inlet
