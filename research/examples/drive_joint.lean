import drive

/-! Joint recovery from an uncertain response. Estimates that come
from a single feasible shock must lie on its nonlinear heat curve. -/
noncomputable section
namespace Kasumi.Drive
open General Set
open scoped Topology

/-! ## Convexity and decay of the scaled derivative -/
section

variable {x y L H r : ℝ}

def curvature (x : ℝ) :=
  4*(x^2-1)*(4+10*x^2+70*x^4+21*x^6+3*x^8) / (9*x^3*(x^2+2)^3)

def weight (x : ℝ) := 2*(x+1)^2 * (3*x^4 + 13*x^2 + 2) / (9*x^2*(x^2+2)^2)

def decay (x : ℝ) :=
  4*(x+1)*(4+6*x^2-22*x^3+20*x^4+x^5+3*x^6) / (9*x^3*(x^2+2)^3)

theorem curvature_rate (hx : 1 ≤ x) : HasDerivAt heatSlope (curvature x) x := by
  have h : 0 < x := zero_lt_one.trans_le hx
  have hd := hasDerivAt_id' x
  have h₂ := hd.pow 2
  have hf := ((((hd.pow 4).const_mul 3).add (h₂.const_mul 13)).add_const 2)
  have hu := (((h₂.sub_const 1).pow 2).const_mul 2).mul hf
  have hv := (h₂.const_mul 9).mul ((h₂.add_const 2).pow 2)
  refine (hu.div hv (by dsimp; positivity)).congr_deriv ?_
  unfold curvature
  field_simp
  ring

theorem weight_rate (hx : 1 ≤ x) : HasDerivAt weight (-decay x) x := by
  have h : 0 < x := zero_lt_one.trans_le hx
  have hd := hasDerivAt_id' x
  have h₂ := hd.pow 2
  have hf := ((((hd.pow 4).const_mul 3).add (h₂.const_mul 13)).add_const 2)
  have hu := (((hd.add_const 1).pow 2).const_mul 2).mul hf
  have hv := (h₂.const_mul 9).mul ((h₂.add_const 2).pow 2)
  refine (hu.div hv (by dsimp; positivity)).congr_deriv ?_
  unfold decay
  field_simp
  ring

theorem weight_pos (hx : 1 ≤ x) : 0 < weight x := by
  have h : 0 < x := zero_lt_one.trans_le hx
  unfold weight
  positivity

theorem slope_factor (x : ℝ) : heatSlope x = (x-1)^2 * weight x := by
  unfold weight heatSlope
  rw [← mul_div_assoc]
  ring

theorem curvature_pos (hx : 1 < x) : 0 < curvature x := by
  have h : 0 < x := zero_lt_one.trans hx
  have h2 : 0 < x^2-1 := by nlinarith
  unfold curvature
  positivity

theorem decay_pos (hx : 1 ≤ x) : 0 < decay x := by
  have h : 0 < x := zero_lt_one.trans_le hx
  have h1 : 0 ≤ x-1 := sub_nonneg.mpr hx
  have h2 : 0 ≤ x^3-1 := sub_nonneg.mpr (one_le_pow₀ hx)
  have e : 4+6*x^2-22*x^3+20*x^4+x^5+3*x^6 =
      4+6*x^2+20*x^3*(x-1)+x^5+3*x^3*(x^3-1)+x^3 := by ring
  rw [decay,e]
  positivity

theorem slope_increasing : StrictMonoOn heatSlope (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun _ h =>
    (curvature_rate h).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]
  exact fun _ hx => (curvature_rate (le_of_lt hx)).deriv.symm ▸ curvature_pos hx

theorem weight_decreasing : StrictAntiOn weight (Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun _ h =>
    (weight_rate h).continuousAt.continuousWithinAt) ?_
  intro x hx
  have h : 1 ≤ x := interior_subset hx
  rw [(weight_rate h).deriv]
  exact neg_neg_of_pos (decay_pos h)

theorem strictly_below (hL : 1 ≤ L) (ho : L < H) :
    heat ((L+H)/2) < (heat L + heat H)/2 := by
  let m := (L+H)/2
  have hl : L < m := by dsimp [m]; linarith
  have hu : m < H := by dsimp [m]; linarith
  have hm := hL.trans hl.le
  have hv {a b : ℝ} (h : 1 ≤ a) (hab : a < b) :=
    exists_hasDerivAt_eq_slope heat heatSlope hab
      (fun _ hz => (heat_derivative (h.trans hz.1)).continuousAt.continuousWithinAt)
      (fun _ hz => heat_derivative (h.trans hz.1.le))
  obtain ⟨x,hx,hx'⟩ := hv hL hl
  obtain ⟨y,hy,hy'⟩ := hv hm hu
  have hs := slope_increasing (hL.trans hx.1.le) (hm.trans hy.1.le) (hx.2.trans hy.1)
  rw [hx',hy',show H-m=m-L by dsimp [m]; ring] at hs
  have hw := (div_lt_div_iff_of_pos_right (sub_pos.mpr hl)).mp hs
  change heat m < _
  linarith

end

/-! ## Cubic comparison and the limiting constant -/
section

variable {L H r u : ℝ}

def point (L H r : ℝ) := L+r*(H-L)

theorem point_mem (h : L ≤ H) (hr : r ∈ Icc (0:ℝ) 1) :
    point L H r ∈ Icc L H := by
  rw [point,mem_Icc]
  constructor <;> nlinarith [hr.1,hr.2]

theorem point_interior (h : L < H) (hr : r ∈ Ioo (0:ℝ) 1) :
    point L H r ∈ Ioo L H := by
  rw [point,mem_Ioo]
  constructor <;> nlinarith [hr.1,hr.2]

theorem slope_compare (hL : 1 ≤ L) (h : L < H) (hr : r ∈ Ioo (0:ℝ) 1) :
    r^2 * heatSlope H < heatSlope (point L H r) := by
  obtain ⟨hx,hy⟩ := point_interior h hr
  have hm := hL.trans_lt hx
  have hu := hL.trans_lt h
  have hw := weight_decreasing hm.le hu.le hy
  have hs : 0 < r*(H-1) := mul_pos hr.1 (sub_pos.mpr hu)
  have hc : r*(H-1) ≤ point L H r - 1 := by
    unfold point
    nlinarith [hr.2]
  rw [slope_factor,slope_factor,← mul_assoc,← mul_pow]
  exact (mul_lt_mul_of_pos_left hw (pow_pos hs _)).trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hc 2) (weight_pos hm.le).le)

/-- Sharp cubic comparison for the fraction of total heat gained. -/
theorem cubic_below (hL : 1 ≤ L) (h : L < H) (hr : r ∈ Ioo (0:ℝ) 1) :
    r^3 * (heat H - heat L) < heat (point L H r) - heat L := by
  let f := fun x => heat (point L x r) - heat L - r^3*(heat x-heat L)
  let g := fun x => heatSlope (point L x r)*r - r^3*heatSlope x
  have hd (x : ℝ) (hx : L ≤ x) : HasDerivAt f (g x) x := by
    have hm := hL.trans (point_mem hx (Ioo_subset_Icc_self hr)).1
    have hp : HasDerivAt (fun z => point L z r) r x := by
      simpa [point] using
        ((((hasDerivAt_id' x).sub_const L).const_mul r).const_add L)
    exact (((heat_derivative hm).comp x hp).sub_const _).sub
      (((heat_derivative (hL.trans hx)).sub_const _).const_mul _)
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope f g h
    (fun _ hx => (hd _ hx.1).continuousAt.continuousWithinAt) (fun _ hx => hd _ hx.1.le)
  have hg : 0 < g x := by
    unfold g
    linarith only [mul_lt_mul_of_pos_right (slope_compare hL hx.1 hr) hr.1]
  have hy : 0 < f H - f L := by
    rw [← (eq_div_iff (sub_pos.mpr h).ne').mp hx']
    exact mul_pos hg (sub_pos.mpr h)
  have hz : f L = 0 := by simp [f,point]
  rw [hz,sub_zero] at hy
  exact sub_pos.mp hy

def penalty (r : ℝ) := r^3+r-1

theorem penalty_strict : StrictMono penalty := by
  intro x y h
  have h0 : 0 < y-x := sub_pos.mpr h
  have h1 : 0 < x^2 + x*y + y^2 + 1 := by
    nlinarith [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
  rw [penalty,penalty]
  linarith only [mul_pos h0 h1]

theorem penalty_root : ∃! r, penalty r = 0 := by
  have hc : Continuous penalty := by unfold penalty; fun_prop
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1)
    hc.continuousOn (show (0:ℝ) ∈ Icc _ _ by norm_num [penalty])
  exact ⟨r,hr,fun t ht => penalty_strict.injective (ht.trans hr.symm)⟩

def threshold := penalty_root.exists.choose

theorem threshold_eq : threshold^3+threshold = 1 :=
  sub_eq_zero.mp penalty_root.exists.choose_spec

theorem threshold_error : penalty threshold = 0 := penalty_root.exists.choose_spec

theorem threshold_bounds : 6823278038/10000000000 < threshold ∧
    threshold < 6823278039/10000000000 := by
  constructor <;> apply penalty_strict.lt_iff_lt.mp <;>
    rw [threshold_error] <;> norm_num [penalty]

theorem threshold_unit : threshold ∈ Ioo (1/2:ℝ) 1 := by
  obtain ⟨h1,h2⟩ := threshold_bounds
  constructor <;> linarith

end

/-! ## A unique optimal feasible estimate -/
section

variable {S : Set ℝ} {L H r s x y a b l u : ℝ}

/-- Widths are positive. Either endpoint can be excluded by S.
The estimator, however, must itself be a feasible shock. -/
structure Extent (S : Set ℝ) (L H : ℝ) : Prop where
  sonic : 1 ≤ L
  order : L < H
  interior : Ioo L H ⊆ S
  ends : closure S = Icc L H

theorem extent_of_response (ha : 0 ≤ a) (hab : a ≤ b) (hlu : l ≤ u) (hu : 1/2 < u)
    (h : recover b l < recover a u) :
    Extent (candidates a b l u) (recover b l) (recover a u) := by
  have hp := (recover_clipped (ha.trans hab) l).1
  exact ⟨hp,h,fun _ hx => (corners ha hab hlu hu).mpr
    ⟨hp.trans_lt hx.1,Ioo_subset_Icc_self hx⟩,closed_range ha hab hlu hu⟩

theorem contained (h : Extent S L H) : S ⊆ Icc L H := by
  rw [← h.ends]
  exact subset_closure

theorem positive_width (h : Extent S L H) : heat L < heat H :=
  heat_strict h.sonic (h.sonic.trans h.order.le) h.order

theorem heat_closure (h : Extent S L H) : closure (heat '' S) = Icc (heat L) (heat H) := by
  have hc : ContinuousOn heat (Icc L H) :=
    fun _ hx => (heat_derivative (h.sonic.trans hx.1)).continuousAt.continuousWithinAt
  refine Subset.antisymm (closure_minimal ?_ isClosed_Icc) ?_
  · rintro _ ⟨x,hx,rfl⟩
    have e := contained h hx
    have hz := h.sonic.trans e.1
    exact ⟨heat_strict.monotoneOn h.sonic hz e.1,
      heat_strict.monotoneOn hz (hz.trans e.2) e.2⟩
  · have he := intermediate_value_Icc h.order.le hc
    have hs : ContinuousOn heat (closure S) := by rw [h.ends]; exact hc
    rw [← h.ends] at he
    exact he.trans hs.image_closure

def crossing (L H r : ℝ) :=
  heat (point L H r) - heat H + r*(heat H-heat L)

theorem crossing_negative (h : Extent S L H) : crossing L H (1/2) < 0 := by
  rw [crossing,show point L H (1/2) = (L+H)/2 by rw [point];ring]
  linarith only [strictly_below h.sonic h.order]

theorem crossing_positive (h : Extent S L H) : 0 < crossing L H threshold := by
  obtain ⟨h1,h2⟩ := threshold_unit
  have hu : threshold ∈ Ioo (0:ℝ) 1 := ⟨by linarith,h2⟩
  have e := cubic_below h.sonic h.order hu
  unfold crossing
  linarith only [e,congrArg (fun z => z*(heat H-heat L)) threshold_eq]

theorem crossing_strict (h : Extent S L H) :
    StrictMonoOn (crossing L H) (Ici 0) := by
  intro x hx y _ hxy
  have h0 : 0 ≤ x := hx
  have hz : 0 < H-L := sub_pos.mpr h.order
  have hx1 : 1 ≤ point L H x := h.sonic.trans (le_add_of_nonneg_right (mul_nonneg h0 hz.le))
  have hlt : point L H x < point L H y := add_lt_add_left (mul_lt_mul_of_pos_right hxy hz) _
  exact add_lt_add (sub_lt_sub_right (heat_strict hx1 (hx1.trans hlt.le) hlt) _)
    (mul_lt_mul_of_pos_right hxy (sub_pos.mpr (positive_width h)))

theorem crossing_exists (h : Extent S L H) :
    ∃! r, 0 ≤ r ∧ crossing L H r = 0 := by
  have ht := threshold_unit
  have hc : ContinuousOn (crossing L H) (Icc (1/2) threshold) := by
    have hp : Continuous (point L H) := by unfold point; fun_prop
    have he : ContinuousOn (fun r => heat (point L H r)) (Icc (1/2) threshold) := by
      intro r hr
      have h0 : r ∈ Icc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans hr.1,
        hr.2.trans ht.2.le⟩
      have hs := h.sonic.trans (point_mem h.order.le h0).1
      exact ((heat_derivative hs).continuousAt.comp hp.continuousAt).continuousWithinAt
    exact (he.sub continuousOn_const).add (continuousOn_id.mul continuousOn_const)
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc ht.1.le hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨(crossing_negative h).le,(crossing_positive h).le⟩)
  have h0 : 0 ≤ r := (by norm_num : (0:ℝ) ≤ 1/2).trans hr.1
  exact ⟨r,⟨h0,he⟩,fun _ hs => (crossing_strict h).injOn hs.1 h0 (hs.2.trans he.symm)⟩

theorem crossing_bounds (h : Extent S L H) (hr : 0 ≤ r) (e : crossing L H r = 0) :
    1/2 < r ∧ r < threshold := by
  have hu : 0 ≤ (1/2 : ℝ) := by norm_num
  have ht := hu.trans threshold_unit.1.le
  rw [← (crossing_strict h).lt_iff_lt hu hr,← (crossing_strict h).lt_iff_lt hr ht,e]
  exact ⟨crossing_negative h,crossing_positive h⟩

/-- Both output coordinates come from one feasible estimate.
Using M-x in place of x gives the same first normalized error. -/
def Fits (S : Set ℝ) (L H x r : ℝ) : Prop :=
  x ∈ S ∧ covers S x (r*(H-L)) ∧ covers (heat '' S) (heat x) (r*(heat H-heat L))

theorem fit_bounds (h : Extent S L H) (f : Fits S L H x r) :
    x ≤ point L H r ∧ heat H - heat x ≤ r*(heat H-heat L) := by
  obtain ⟨_,he⟩ := (endpoints h.ends h.order.le _ _).mp f.2.1
  have ht := ((endpoints (heat_closure h) (positive_width h).le _ _).mp f.2.2).1
  exact ⟨by rw [point];linarith,ht⟩

theorem fit_at_root (h : Extent S L H) (hr : 0 ≤ r) (e : crossing L H r = 0)
    (hs : r ≤ s) : Fits S L H (point L H r) s := by
  obtain ⟨hl,hu⟩ := crossing_bounds h hr e
  have hm := point_interior h.order (show r ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith,hu.trans threshold_unit.2⟩)
  refine ⟨h.interior hm,?_,?_⟩
  · rw [endpoints h.ends h.order.le,point]
    have h1 := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h.order.le)
    have h2 := mul_lt_mul_of_pos_right hl (sub_pos.mpr h.order)
    constructor <;> linarith only [h1,h2]
  · rw [endpoints (heat_closure h) (positive_width h).le]
    have h1 := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (positive_width h).le)
    have h2 := mul_lt_mul_of_pos_right hl (sub_pos.mpr (positive_width h))
    unfold crossing at e
    constructor <;> linarith only [h1,h2,e]

theorem fitted_minimum (h : Extent S L H) (e : crossing L H r = 0)
    (f : Fits S L H x s) : r ≤ s := by
  by_contra! hsr
  have h₁ := sub_pos.mpr h.order
  have h₂ := sub_pos.mpr (positive_width h)
  obtain ⟨hl,hu⟩ := fit_bounds h f
  have hlt : x < point L H r := hl.trans_lt (add_lt_add_left (mul_lt_mul_of_pos_right hsr h₁) L)
  have hx := h.sonic.trans (contained h f.1).1
  have ht := heat_strict hx (hx.trans hlt.le) hlt
  unfold crossing at e
  linarith only [hu,e,ht,mul_lt_mul_of_pos_right hsr h₂]

theorem fitted_center (h : Extent S L H) (e : crossing L H r = 0)
    (f : Fits S L H x r) : x = point L H r := by
  obtain ⟨hl,hu⟩ := fit_bounds h f
  have hx := h.sonic.trans (contained h f.1).1
  have ht := (heat_strict.le_iff_le (hx.trans hl) hx).mp
  unfold crossing at e
  exact le_antisymm hl (ht (by linarith))

theorem joint (h : Extent S L H) :
    ∃ r, 1/2 < r ∧ r < threshold ∧ crossing L H r = 0 ∧
      (∀ s, (∃ x, Fits S L H x s) ↔ r ≤ s) ∧
      (∀ x, Fits S L H x r ↔ x = point L H r) := by
  obtain ⟨r,⟨hr,he⟩,_⟩ := crossing_exists h
  have hw := crossing_bounds h hr he
  refine ⟨r,hw.1,hw.2,he,fun _ => ⟨fun ⟨_,hf⟩ => fitted_minimum h he hf,
    fun hs => ⟨_,fit_at_root h hr he hs⟩⟩, fun _ => ⟨fitted_center h he,?_⟩⟩
  rintro rfl
  exact fit_at_root h hr he le_rfl

end

/-! ## Two strictly supersonic inputs near the limit -/
section

variable {L H r ε k : ℝ}

def factor (x : ℝ) := 2*(x+1)^3 / (9*x*(x^2+2))

theorem factor_heat (x : ℝ) : heat (1+x) = x^3*factor (1+x) := by
  rw [heat,factor,← mul_div_assoc]
  ring

/-- Desingularized crossing for two strictly supersonic endpoints
L = 1+t² and H = 1+t. -/
def scaled (r t : ℝ) :=
  let z := t+r*(1-t)
  z^3*factor (1+t*z) - factor (1+t) + r*(factor (1+t)-t^3*factor (1+t^2))

theorem scaling (r t : ℝ) :
    crossing (1+t^2) (1+t) r = t^3*scaled r t := by
  rw [crossing,show point (1+t^2) (1+t) r = 1+t*(t+r*(1-t)) by rw [point];ring,
    factor_heat,factor_heat,factor_heat]
  simp only [scaled]
  ring

theorem scaled_zero (r : ℝ) : scaled r 0 = (16/27)*penalty r := by
  simp [scaled,factor,penalty]
  ring

theorem scaled_continuous (r : ℝ) : ContinuousAt (scaled r) 0 := by
  unfold scaled factor
  fun_prop (disch := norm_num)

theorem near_sonic (hr : r < threshold) (hε : 0 < ε) :
    ∃ t : ℚ, 0 < (t : ℝ) ∧ (t : ℝ) < ε ∧ (t : ℝ) < 1 ∧
      crossing (1+(t : ℝ)^2) (1+(t : ℝ)) r < 0 := by
  have hp : penalty r < 0 := (penalty_strict hr).trans_eq threshold_error
  have hn : scaled r 0 < 0 := by
    rw [scaled_zero]
    exact mul_neg_of_pos_of_neg (by norm_num) hp
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp
    ((scaled_continuous r).eventually (gt_mem_nhds hn))
  obtain ⟨t,ht,h⟩ := exists_rat_btwn (lt_min hε (lt_min zero_lt_one hδ))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  refine ⟨t,ht,h₁,h₃,?_⟩
  rw [scaling]
  exact mul_neg_of_pos_of_neg (pow_pos ht _) (he (by rw [Real.dist_eq,sub_zero,abs_of_pos ht];exact h₄))

theorem recover_response (hk : 0 ≤ k) (hL : 1 < L) :
    recover k (response k L) = L := by
  obtain ⟨h,e⟩ := recover_spec hk (response_gt hk hL)
  exact (strict hk).injOn h.le hL.le e

theorem exact_pair (hk : 0 ≤ k) (hL : 1 < L) (h : L < H) :
    candidates k k (response k L) (response k H) = Icc L H := by
  have hu := strict hk hL.le (hL.trans h).le h
  rw [(attained hk le_rfl hu.le (response_gt hk hL)).1,
    recover_response hk hL,recover_response hk (hL.trans h)]

theorem two_obstructions (hn : crossing L H r < 0) :
    ¬ ∃ x, 1 ≤ x ∧ |L-x| ≤ r*(H-L) ∧ |heat H-heat x| ≤ r*(heat H-heat L) := by
  rintro ⟨x,hx,h1,h2⟩
  have hp : x ≤ point L H r := by
    rw [point]
    linarith only [(abs_le.mp h1).1]
  have he := heat_strict.monotoneOn hx (hx.trans hp) hp
  unfold crossing at hn
  linarith only [he,hn,(abs_le.mp h2).2]

end

/-! ## Moving the lower input towards the upper one -/
section

variable {L H r ε k : ℝ}

theorem crossing_diagonal (h : 1 < H) (r : ℝ) :
    HasDerivAt (fun x => crossing x H r) ((1-2*r)*heatSlope H) H := by
  have hi := hasDerivAt_id' H
  have hp : HasDerivAt (fun x => point x H r) (1+r*(-1)) H :=
    hi.add ((hi.const_sub H).const_mul r)
  have hd : HasDerivAt heat (heatSlope H) (point H H r) := by
    simpa [point] using heat_derivative h.le
  refine (((hd.comp H hp).sub_const (heat H)).add
    (((heat_derivative h.le).const_sub (heat H)).const_mul r)).congr_deriv ?_
  ring

theorem near_diagonal (hH : 1 < H) (h : L < H) (hr : 1/2 < r) :
    ∃ y ∈ Ioo L H, 0 < crossing y H r := by
  have h0 : 0 < heatSlope H := by
    rw [slope_factor]
    exact mul_pos (pow_pos (sub_pos.mpr hH) _) (weight_pos hH.le)
  have hn := mul_neg_of_neg_of_pos (show 1-2*r < 0 by linarith) h0
  have hd := hasDerivAt_iff_tendsto_slope.mp (crossing_diagonal hH r)
  have hs := (hd.mono_left (nhdsLT_le_nhdsNE H)).eventually (gt_mem_nhds hn)
  have hm : ∀ᶠ y in 𝓝[<] H, y ∈ Ioo L H := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)]
      with y hy hy'
    exact ⟨hy',hy⟩
  obtain ⟨y,hy,hx⟩ := (hm.and hs).exists
  refine ⟨y,hy,?_⟩
  change slope _ H y < 0 at hx
  rw [slope_def_field] at hx
  have hz : crossing H H r = 0 := by simp [crossing,point]
  rw [hz,sub_zero,div_lt_iff_of_neg (sub_neg.mpr hy.2),zero_mul] at hx
  exact hx

theorem attain_rate (hr : 1/2 < r) (ht : r < threshold) (hε : 0 < ε) :
    ∃ L H, 1 < L ∧ L < H ∧ H < 1+ε ∧ crossing L H r = 0 := by
  obtain ⟨t,ht0,hte,ht1,hx⟩ := near_sonic ht hε
  let A := 1+(t : ℝ)^2
  let H := 1+(t : ℝ)
  have hA : 1 < A := lt_add_of_pos_right _ (pow_pos ht0 _)
  have hAH : A < H := by unfold A H; nlinarith
  obtain ⟨B,hB,hb⟩ := near_diagonal (hA.trans hAH) hAH hr
  have hc : ContinuousOn (fun x => crossing x H r) (Icc A B) := by
    intro x hx
    have hl := hA.le.trans hx.1
    have he : 1 ≤ point x H r := hl.trans (le_add_of_nonneg_right (mul_nonneg
      (by linarith) (sub_nonneg.mpr (hx.2.trans hB.2.le))))
    have hp : Continuous (fun y => point y H r) := by unfold point;fun_prop
    exact ((((heat_derivative he).continuousAt.comp (f := fun y => point y H r) hp.continuousAt).sub continuousAt_const).add
      (continuousAt_const.mul (continuousAt_const.sub
        (heat_derivative hl).continuousAt))).continuousWithinAt
  obtain ⟨L,hL,he⟩ := intermediate_value_Icc hB.1.le hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨hx.le,hb.le⟩)
  exact ⟨L,H,hA.trans_le hL.1,hL.2.trans_lt hB.2,add_lt_add_left hte _,he⟩

end

/-! ## Exact range of the best attainable errors -/
section

variable {S : Set ℝ} {L H r ε k : ℝ}

theorem front_cover (S : Set ℝ) (M x R : ℝ) :
    covers ((fun q => M-q) '' S) (M-x) R ↔ covers S x R := by
  constructor
  · intro h y hy
    have he := h (M-y) ⟨y,hy,rfl⟩
    rw [sub_sub_sub_cancel_left,abs_sub_comm] at he
    exact he
  · rintro h _ ⟨y,hy,rfl⟩
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact h _ hy

def allowed (S : Set ℝ) (L H : ℝ) := {r | ∃ x, Fits S L H x r}

theorem criterion (h : Extent S L H) (hr : 0 ≤ r) :
    r ∈ allowed S L H ↔ 0 ≤ crossing L H r := by
  obtain ⟨s,hs,_,he,hf,_⟩ := joint h
  have hs0 : 0 ≤ s := by linarith
  exact (hf r).trans (((crossing_strict h).le_iff_le hs0 hr).symm.trans (by rw [he]))

theorem least_rate (h : Extent S L H) (hr : 0 ≤ r) (he : crossing L H r = 0) :
    IsLeast (allowed S L H) r :=
  ⟨⟨_,fit_at_root h hr he le_rfl⟩,fun _ ⟨_,hf⟩ => fitted_minimum h he hf⟩

/-- All optimal normalized errors for a fixed coefficient k and strictly
supersonic, nonconstant data ranges with upper Mach endpoint below 1+ε. -/
def rates (k ε : ℝ) :=
  {r | ∃ l u, 1/2 < l ∧ l < u ∧ recover k u < 1+ε ∧
    IsLeast (allowed (candidates k k l u) (recover k l) (recover k u)) r}

theorem rates_exact (hk : 0 ≤ k) (hε : 0 < ε) :
    rates k ε = Ioo (1/2) threshold := by
  ext r
  constructor
  · rintro ⟨l,u,hl,hlu,_,hm⟩
    have hu := hl.trans hlu
    obtain ⟨hL,eL⟩ := recover_spec hk hl
    obtain ⟨hH,eH⟩ := recover_spec hk hu
    have h := ((strict hk).lt_iff_lt hL.le hH.le).mp (eL.trans_lt (hlu.trans_eq eH.symm))
    have he := extent_of_response hk le_rfl hlu.le hu h
    obtain ⟨s,⟨hs,hs'⟩,_⟩ := crossing_exists he
    rw [hm.unique (least_rate he hs hs')]
    exact crossing_bounds he hs hs'
  · intro hr
    obtain ⟨L,H,hL,h,hH,e⟩ := attain_rate hr.1 hr.2 hε
    have hU := hL.trans h
    refine ⟨response k L,response k H,response_gt hk hL,
      strict hk hL.le hU.le h,?_,?_⟩
    · rw [recover_response hk hU]
      exact hH
    · rw [recover_response hk hL,recover_response hk hU,exact_pair hk hL h]
      exact least_rate ⟨hL.le,h,Ioo_subset_Icc_self,isClosed_Icc.closure_eq⟩
        ((by norm_num : (0:ℝ) ≤ 1/2).trans hr.1.le) e

theorem rate_extrema (hk : 0 ≤ k) (hε : 0 < ε) :
    IsGLB (rates k ε) (1/2) ∧ IsLUB (rates k ε) threshold := by
  rw [rates_exact hk hε]
  exact ⟨isGLB_Ioo threshold_unit.1,isLUB_Ioo threshold_unit.1⟩

end

/-! ## Sharpness with rational data -/
section

variable {r ε : ℝ}

/-- Two finite rational readings already approach the worst case.
The obstruction uses only the Mach error at the lower shock and
the heat error at the upper shock. -/
theorem sharp {k : ℚ} (hk : 0 ≤ k) (hr : r < threshold) (hε : 0 < ε) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧ (t : ℝ) < ε ∧
      let L := 1+t^2
      let H := 1+t
      let l := trial k L
      let u := trial k H
      let S := candidates k k l u
      1/2 < l ∧ l < u ∧ S = Icc (L : ℝ) (H : ℝ) ∧
      (¬ ∃ x : ℝ, 1 ≤ x ∧ |(L : ℝ)-x| ≤ r*((H : ℝ)-L) ∧
        |heat H-heat x| ≤ r*(heat H-heat L)) ∧
      ∃ s ∈ Ioo r threshold, IsLeast (allowed S L H) s := by
  obtain ⟨t,ht,hte,ht1,hx⟩ := near_sonic hr hε
  refine ⟨t,by exact_mod_cast ht,by exact_mod_cast ht1,hte,?_⟩
  let L := 1+t^2
  let H := 1+t
  have hL : 1 < (L : ℝ) := by
    simp only [L,Rat.cast_add,Rat.cast_one,Rat.cast_pow]
    exact lt_add_of_pos_right _ (pow_pos ht _)
  have h : (L : ℝ) < (H : ℝ) := by
    simp only [L,H,Rat.cast_add,Rat.cast_one,Rat.cast_pow]
    nlinarith
  have hk' : 0 ≤ (k : ℝ) := by exact_mod_cast hk
  have hl : 1/2 < trial k L := by
    have he := response_gt hk' hL
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    rwa [trial_cast]
  have hu : trial k L < trial k H := by
    have he := strict hk' hL.le (hL.trans h).le h
    rw [← trial_cast,← trial_cast] at he
    exact_mod_cast he
  have hs : candidates k k (trial k L) (trial k H) = Icc (L : ℝ) (H : ℝ) := by
    rw [trial_cast,trial_cast,exact_pair hk' hL h]
  have hn : crossing L H r < 0 := by
    simpa only [L,H,Rat.cast_add,Rat.cast_one,Rat.cast_pow] using hx
  have he : Extent (candidates k k (trial k L) (trial k H)) L H := by
    rw [hs]
    exact ⟨hL.le,h,Ioo_subset_Icc_self,isClosed_Icc.closure_eq⟩
  obtain ⟨s,⟨hs0,hse⟩,_⟩ := crossing_exists he
  have hm := least_rate he hs0 hse
  have hsr : r < s := by
    by_contra hnot
    have hsr := le_of_not_gt hnot
    exact (not_le_of_gt hn) ((criterion he (hs0.trans hsr)).mp ⟨_,fit_at_root he hs0 hse hsr⟩)
  exact ⟨hl,hu,hs,two_obstructions hn,s,⟨hsr,(crossing_bounds he hs0 hse).2⟩,hm⟩

end

end Kasumi.Drive

#print axioms Kasumi.Drive.curvature_rate
#print axioms Kasumi.Drive.weight_rate
#print axioms Kasumi.Drive.weight_pos
#print axioms Kasumi.Drive.slope_factor
#print axioms Kasumi.Drive.curvature_pos
#print axioms Kasumi.Drive.decay_pos
#print axioms Kasumi.Drive.slope_increasing
#print axioms Kasumi.Drive.weight_decreasing
#print axioms Kasumi.Drive.strictly_below
#print axioms Kasumi.Drive.point_mem
#print axioms Kasumi.Drive.point_interior
#print axioms Kasumi.Drive.slope_compare
#print axioms Kasumi.Drive.cubic_below
#print axioms Kasumi.Drive.penalty_strict
#print axioms Kasumi.Drive.penalty_root
#print axioms Kasumi.Drive.threshold_eq
#print axioms Kasumi.Drive.threshold_error
#print axioms Kasumi.Drive.threshold_bounds
#print axioms Kasumi.Drive.threshold_unit
#print axioms Kasumi.Drive.extent_of_response
#print axioms Kasumi.Drive.contained
#print axioms Kasumi.Drive.positive_width
#print axioms Kasumi.Drive.heat_closure
#print axioms Kasumi.Drive.crossing_negative
#print axioms Kasumi.Drive.crossing_positive
#print axioms Kasumi.Drive.crossing_strict
#print axioms Kasumi.Drive.crossing_exists
#print axioms Kasumi.Drive.crossing_bounds
#print axioms Kasumi.Drive.fit_bounds
#print axioms Kasumi.Drive.fit_at_root
#print axioms Kasumi.Drive.fitted_minimum
#print axioms Kasumi.Drive.fitted_center
#print axioms Kasumi.Drive.joint
#print axioms Kasumi.Drive.factor_heat
#print axioms Kasumi.Drive.scaling
#print axioms Kasumi.Drive.scaled_zero
#print axioms Kasumi.Drive.scaled_continuous
#print axioms Kasumi.Drive.near_sonic
#print axioms Kasumi.Drive.recover_response
#print axioms Kasumi.Drive.exact_pair
#print axioms Kasumi.Drive.two_obstructions
#print axioms Kasumi.Drive.crossing_diagonal
#print axioms Kasumi.Drive.near_diagonal
#print axioms Kasumi.Drive.attain_rate
#print axioms Kasumi.Drive.front_cover
#print axioms Kasumi.Drive.criterion
#print axioms Kasumi.Drive.least_rate
#print axioms Kasumi.Drive.rates_exact
#print axioms Kasumi.Drive.rate_extrema
#print axioms Kasumi.Drive.sharp
