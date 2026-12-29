import ImpactCalibration

/-! Deterministic resolution. For two exponents at distance at most w,
the largest hidden heat change lies at the stiffening constraint. -/
noncomputable section
namespace Kasumi.Impact.Shot
open Set Filter
open scoped Topology

variable (o : Shot)

def closed (g : ℝ) := o.factor * Shape.extended o.r g
def edge (w : ℝ) := max 1 (o.G-w)
def breadth (w : ℝ) := o.high - o.closed (o.edge w)
def blend (g t : ℝ) := t*g + (1-t)*((1+o.G)/2)

theorem closed_one : o.closed 1 = o.low := by simp [closed,Shape.extended,low]
theorem closed_eq {g : ℝ} (h : 1 < g) : o.closed g = o.loss g := by
  simp [closed,Shape.extended,loss,h.ne']
theorem closed_cap : o.closed o.G = o.high := o.closed_eq o.G_gt

theorem continuous_closed : ContinuousOn o.closed (Ici 1) := by
  apply continuousOn_const.mul
  intro g hg
  rcases (show 1 ≤ g from hg).eq_or_lt with rfl|gt
  · exact (Shape.endpoint_deriv o.r_gt).continuousWithinAt
  apply ContinuousAt.continuousWithinAt
  apply ((Shape.continuous o.r_gt).continuousAt (Ioi_mem_nhds gt)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds gt] with x hx
  exact if_neg (ne_of_gt hx)

theorem increasing : StrictMonoOn o.closed (Ici 1) := by
  intro g hg h _ e
  have ge : 1 ≤ g := hg
  rw [o.closed_eq (ge.trans_lt e)]
  rcases ge.eq_or_lt with rfl|gt
  · rw [closed_one]
    exact mul_lt_mul_of_pos_left (Shape.lower e o.r_gt) o.factor_pos
  rw [o.closed_eq gt]
  exact mul_lt_mul_of_pos_left (Shape.strictMono o.r_gt gt (gt.trans e) e) o.factor_pos

theorem blend_mem {g t : ℝ} (hg : g ∈ Icc 1 o.G) (ht : t ∈ Ioo (0:ℝ) 1) :
    o.blend g t ∈ o.allowed := by
  apply o.open_allowed
  unfold blend
  obtain ⟨a,b⟩ := hg
  obtain ⟨c,d⟩ := ht
  constructor <;> nlinarith [o.G_gt]

theorem blend_limit {g : ℝ} (hg : g ∈ Icc 1 o.G) :
    Tendsto (fun t => o.closed (o.blend g t)) (𝓝[<] 1) (𝓝 (o.closed g)) := by
  have h : Tendsto (o.blend g) (𝓝[<] 1) (𝓝[Ici 1] g) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have c : Continuous (o.blend g) := by unfold blend; fun_prop
      simpa [blend] using (c.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
    exact (o.blend_mem hg ht).1.le
  exact (o.continuous_closed g hg.1).tendsto.comp h

theorem edge_mem {w : ℝ} (h : 0 ≤ w) : o.edge w ∈ Icc 1 o.G :=
  ⟨le_max_left _ _,max_le o.G_gt.le (sub_le_self _ h)⟩

theorem edge_ge (w : ℝ) : o.edge w ∈ Ici 1 := le_max_left 1 (o.G-w)

theorem width_mono : Monotone o.breadth := by
  intro v w h
  refine sub_le_sub_left (o.increasing.monotoneOn (o.edge_ge w) (o.edge_ge v) ?_) _
  exact max_le_max le_rfl (sub_le_sub_left h _)

theorem width_zero : o.breadth 0 = 0 := by
  rw [breadth,edge,sub_zero,max_eq_right o.G_gt.le,closed_cap,sub_self]
theorem width_nonneg {w : ℝ} (h : 0 ≤ w) : 0 ≤ o.breadth w :=
  o.width_zero.ge.trans (o.width_mono h)

theorem saturation {w : ℝ} (h : o.G-1 ≤ w) : o.breadth w = 2*o.radius := by
  rw [breadth,edge,max_eq_left (by linarith only [h] : o.G-w ≤ 1),closed_one,radius]
  ring

theorem resolution_strict {v w : ℝ} (h : v < w) (hv : v < o.G - 1) :
    o.breadth v < o.breadth w := by
  refine sub_lt_sub_left (o.increasing (o.edge_ge w) (o.edge_ge v) ?_) _
  exact max_lt (lt_of_lt_of_le (by linarith only [hv] : 1 < o.G-v) (le_max_right _ _))
    (lt_of_lt_of_le (sub_lt_sub_left h _) (le_max_right _ _))

theorem chord {x y : ℝ} (hx : x ∈ o.allowed) (hy : y ∈ o.allowed) (h : x ≤ y) :
    o.loss y - o.loss x ≤ o.breadth (y-x) := by
  rcases h.eq_or_lt with he|he
  · rw [he,sub_self,sub_self,width_zero]
  have hm : x ≤ o.G-(y-x) := by linarith only [hy.2.1]
  have hp := hx.1.trans_le hm
  have d := (Shape.diffs_strictMono (hs := [y-x]) (by simpa using he) o.r_gt).monotoneOn
    hx.1 hp hm
  change Shape.F (x+(y-x)) o.r - Shape.F x o.r ≤
    Shape.F (o.G-(y-x)+(y-x)) o.r - Shape.F (o.G-(y-x)) o.r at d
  rw [add_sub_cancel,sub_add_cancel] at d
  rw [breadth,edge,max_eq_right hp.le,o.closed_eq hp,high,loss,loss,loss,loss,
    ←mul_sub,←mul_sub]
  exact mul_le_mul_of_nonneg_left d o.factor_pos.le

theorem diameter {x y w : ℝ} (hx : x ∈ o.allowed) (hy : y ∈ o.allowed)
    (h : |y-x| ≤ w) : |o.loss y-o.loss x| ≤ o.breadth w := by
  have mono (a b : ℝ) (ha : a ∈ o.allowed) (hb : b ∈ o.allowed) (hab : a ≤ b) :
      o.loss a ≤ o.loss b := by
    rw [←o.closed_eq ha.1,←o.closed_eq hb.1]
    exact o.increasing.monotoneOn ha.1.le hb.1.le hab
  rcases le_total x y with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr (mono x y hx hy e))]
    exact (o.chord hx hy e).trans (o.width_mono ((abs_le.mp h).2))
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (mono y x hy hx e))]
  rw [abs_sub_comm] at h
  exact (o.chord hy hx e).trans (o.width_mono ((abs_le.mp h).2))

theorem diameter_iff {w e : ℝ} :
    (∀ x ∈ o.allowed, ∀ y ∈ o.allowed, |y-x| ≤ w → |o.loss y-o.loss x| ≤ e) ↔
    (∀ x ∈ Icc 1 o.G, ∀ y ∈ Icc 1 o.G, x ≤ y → y-x ≤ w → o.closed y - o.closed x ≤ e) := by
  constructor
  · intro h x hx y hy le hd
    apply le_of_tendsto ((o.blend_limit hy).sub (o.blend_limit hx))
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
    have tx := o.blend_mem hx ht
    have ty := o.blend_mem hy ht
    have d : |o.blend y t - o.blend x t| ≤ w := by
      rw [show o.blend y t - o.blend x t = t*(y-x) by unfold blend; ring,
        abs_of_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr le))]
      exact (mul_le_of_le_one_left (sub_nonneg.mpr le) ht.2.le).trans hd
    rw [o.closed_eq tx.1,o.closed_eq ty.1]
    exact (le_abs_self _).trans (h _ tx _ ty d)
  intro h x hx y hy hd
  have ix : x ∈ Icc 1 o.G := ⟨hx.1.le,hx.2.1⟩
  have iy : y ∈ Icc 1 o.G := ⟨hy.1.le,hy.2.1⟩
  rw [←o.closed_eq hy.1,←o.closed_eq hx.1]
  rcases le_total x y with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr (o.increasing.monotoneOn ix.1 iy.1 he))]
    exact h x ix y iy he (abs_le.mp hd).2
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (o.increasing.monotoneOn iy.1 ix.1 he))]
  exact h y iy x ix he (by linarith only [(abs_le.mp hd).1])

theorem closed_diameter {w x y : ℝ} (hx : x ∈ Icc 1 o.G) (hy : y ∈ Icc 1 o.G)
    (hxy : x ≤ y) (he : y-x ≤ w) : o.closed y - o.closed x ≤ o.breadth w :=
  o.diameter_iff.mp
    (fun _ ha _ hb h => o.diameter ha hb h) x hx y hy hxy he

theorem exact_resolution {w e : ℝ} (hw : 0 ≤ w) :
    (∀ x ∈ o.allowed, ∀ y ∈ o.allowed, |y-x| ≤ w → |o.loss y-o.loss x| ≤ e) ↔
      o.breadth w ≤ e := by
  refine ⟨fun h => ?_,fun he _ hx _ hy h => (o.diameter hx hy h).trans he⟩
  have h₁ : o.G-o.edge w ≤ w := by
    linarith only [show o.G-w ≤ o.edge w from le_max_right 1 (o.G-w)]
  rw [breadth,←o.closed_cap]
  exact o.diameter_iff.mp h _ (o.edge_mem hw) _ ⟨o.G_gt.le,le_rfl⟩ (o.edge_mem hw).2 h₁

end Kasumi.Impact.Shot
#print axioms Kasumi.Impact.Shot.closed_one
#print axioms Kasumi.Impact.Shot.closed_eq
#print axioms Kasumi.Impact.Shot.closed_cap
#print axioms Kasumi.Impact.Shot.continuous_closed
#print axioms Kasumi.Impact.Shot.increasing
#print axioms Kasumi.Impact.Shot.blend_mem
#print axioms Kasumi.Impact.Shot.blend_limit
#print axioms Kasumi.Impact.Shot.edge_mem
#print axioms Kasumi.Impact.Shot.edge_ge
#print axioms Kasumi.Impact.Shot.width_mono
#print axioms Kasumi.Impact.Shot.width_zero
#print axioms Kasumi.Impact.Shot.width_nonneg
#print axioms Kasumi.Impact.Shot.saturation
#print axioms Kasumi.Impact.Shot.resolution_strict
#print axioms Kasumi.Impact.Shot.chord
#print axioms Kasumi.Impact.Shot.diameter
#print axioms Kasumi.Impact.Shot.diameter_iff
#print axioms Kasumi.Impact.Shot.closed_diameter
#print axioms Kasumi.Impact.Shot.exact_resolution
