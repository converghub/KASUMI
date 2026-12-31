import onset_noise

/-! Exact ambiguity of activated rates under bounded entropy error.

Two readings within twice the noise level can produce the same datum.
The largest distance between the corresponding activated rates occurs
at unit spatial weight and one argument exactly at activation. This
yields a diameter, including the saturation and small-noise regimes.

For the rational clock, a second question is when the largest
time-weighted diameter occurs at the terminal time. The answer holds
for all noise levels exactly up to time one. A sharp noise threshold
extends the criterion to the time of maximal decline per unit clock
advance. Beyond that time we give separate necessary and sufficient
bounds. These are scalar estimates on the specified entropy law. -/

noncomputable section
namespace Kasumi.Onset.Power
open Entropy Set Filter
open scoped Topology

variable {B R η d k u v x y z : ℝ}

section PowerHead

def high (B R η d : ℝ) :=
  raw B (min (rise B (R^2)) (rise B (d^2)+2*η))

def gap (B R η d : ℝ) := Real.sqrt (high B R η d) - d

theorem square (hx : x ∈ Icc (0:ℝ) (1/4)) : x^2 ∈ Icc (0:ℝ) (1/2) :=
  ⟨sq_nonneg _,(pow_le_pow_left₀ hx.1 hx.2 2).trans (by norm_num)⟩

theorem high_reading (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) :
    high B R η d ∈ Icc (d^2) (R^2) ∧
    rise B (high B R η d) = min (rise B (R^2)) (rise B (d^2)+2*η) := by
  have hB := one_pos.trans_le h
  have s := square hr
  have t := square (Icc_subset_Icc_right hr.2 hd)
  have j := rise_strict hB
  have hu : rise B (d^2) ≤ min (rise B (R^2)) (rise B (d^2)+2*η) :=
    le_min (j.monotoneOn t s (pow_le_pow_left₀ hd.1 hd.2 2)) (by linarith only [he])
  have l : 0 ≤ rise B (d^2) :=
    (rise_zero hB).symm.le.trans (j.monotoneOn ⟨le_rfl,by norm_num⟩ t t.1)
  obtain ⟨v,hv⟩ := from_data hB s ⟨l.trans hu,min_le_left _ _⟩
  exact ⟨⟨(j.le_iff_le t (Icc_subset_Icc_right s.2 v)).mp (by rwa [hv]),v.2⟩,hv⟩

theorem high_spec (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) :
    high B R η d ∈ Icc (d^2) (R^2) ∧
    rise B (high B R η d)-rise B (d^2) ≤ 2*η := by
  obtain ⟨s,j⟩ := high_reading h hr he hd
  exact ⟨s,by rw [j,sub_le_iff_le_add']; exact min_le_right _ _⟩

theorem gap_range (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) : gap B R η d ∈ Icc 0 (R-d) := by
  have j := (high_spec h hr he hd).1
  exact ⟨sub_nonneg.mpr ((Real.sqrt_sq hd.1).symm.le.trans (Real.sqrt_le_sqrt j.1)),
    sub_le_sub ((Real.sqrt_le_sqrt j.2).trans_eq (Real.sqrt_sq hr.1)) le_rfl⟩

theorem gap_le_iff (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) (hx : 0 ≤ x) :
    x ≤ gap B R η d ↔ d+x ≤ R ∧ rise B ((d+x)^2)-rise B (d^2) ≤ 2*η := by
  have hp := add_nonneg hd.1 hx
  have s := square hr
  have j := rise_strict (one_pos.trans_le h)
  obtain ⟨t,v⟩ := high_reading h hr he hd
  have p : high B R η d ∈ Icc (0:ℝ) (1/2) := ⟨(sq_nonneg _).trans t.1,t.2.trans s.2⟩
  rw [gap,le_sub_iff_add_le',Real.le_sqrt hp p.1]
  constructor
  · intro hu
    have hu' := hu.trans t.2
    exact ⟨(Real.sqrt_sq hp).symm.le.trans ((Real.sqrt_le_sqrt hu').trans_eq (Real.sqrt_sq hr.1)),
      sub_le_iff_le_add'.mpr ((j.monotoneOn ⟨sq_nonneg _,hu.trans p.2⟩ p hu).trans
        (v.le.trans (min_le_right _ _)))⟩
  rintro ⟨a,b⟩
  have e := square (x := d+x) ⟨hp,a.trans hr.2⟩
  rw [← j.le_iff_le e p,v]
  exact le_min (j.monotoneOn e s (pow_le_pow_left₀ hp a 2)) (sub_le_iff_le_add'.mp b)

end PowerHead

section Shape

def signal (B x : ℝ) := rise B (x^2)

def numerator (x : ℝ) := 2*x*(1-2*x^2)

def tangent (B x : ℝ) := numerator x / product B (x^2)

theorem increasing (h : 1 ≤ B) : StrictMonoOn (signal B) (Icc (0:ℝ) (1/4)) := by
  intro x hx y hy e
  apply rise_strict (one_pos.trans_le h) (square hx) (square hy)
  nlinarith only [mul_pos (sub_pos.mpr e) (add_pos_of_nonneg_of_pos hx.1 (hx.1.trans_lt e))]

theorem signal_derivative (h : 1 ≤ B) (hx : x ∈ Icc (0:ℝ) (1/4)) :
    HasDerivAt (signal B) (tangent B x) x := by
  have p := (product_pos (one_pos.trans_le h) (square hx)).ne'
  have r := (product_pos (one_pos.trans_le h) (u := 0) ⟨le_rfl,by norm_num⟩).ne'
  have e := (hasDerivAt_id' x).pow 2
  have f : HasDerivAt (fun t => product B (t^2)) (numerator x) x := by
    refine ((e.const_add B).mul ((e.const_sub 1).const_add B)).congr_deriv ?_
    dsimp [numerator]
    ring
  unfold signal rise tangent
  refine ((f.div_const (product B 0)).log (div_ne_zero p r)).congr_deriv ?_
  field_simp

theorem numerator_gain (hx : x ∈ Icc (0:ℝ) (1/4)) (hy : y ∈ Icc (0:ℝ) (1/4))
    (e : x ≤ y) : (y-x)*(5/4) ≤ numerator y - numerator x := by
  have p := pow_le_pow_left₀ hx.1 hx.2 2
  have t := pow_le_pow_left₀ hy.1 hy.2 2
  have u := mul_le_mul hx.2 hy.2 hy.1 (by norm_num)
  have j : 5/4 ≤ 2 - 4*(y^2+x*y+x^2) := by linarith only [p,t,u]
  have d : numerator y - numerator x = (y-x)*(2-4*(y^2+x*y+x^2)) := by unfold numerator;ring
  rw [d]
  exact mul_le_mul_of_nonneg_left j (sub_nonneg.mpr e)

theorem denominator_gain (B : ℝ) (hx : x ∈ Icc (0:ℝ) (1/4)) (hy : y ∈ Icc (0:ℝ) (1/4))
    (e : x ≤ y) : product B (y^2) - product B (x^2) ≤ (y-x)/2 := by
  have p := mul_le_mul_of_nonneg_left (show y+x ≤ 1/2 by linarith only [hx.2,hy.2])
    (sub_nonneg.mpr e)
  have f : y^2-x^2 ≤ (y-x)/2 := by linarith only [p]
  have t := sub_nonneg.mpr (pow_le_pow_left₀ hx.1 e 2)
  rw [product_step]
  exact (mul_le_of_le_one_right t (by linarith only [sq_nonneg x,sq_nonneg y])).trans f

theorem tangent_gain (h : 1 ≤ B) (hx : x ∈ Icc (0:ℝ) (1/4)) (hy : y ∈ Icc (0:ℝ) (1/4))
    (e : x ≤ y) : (y-x) / product B 0 ≤ tangent B y - tangent B x := by
  have f := one_pos.trans_le h
  have a := product_pos f (square hx)
  have b := product_pos f (square hy)
  have p : 2 ≤ product B 0 := by rw [product_zero];nlinarith only [h,sq_nonneg (B-1)]
  have t := p.trans ((product_strict B).monotoneOn ⟨le_rfl,by norm_num⟩ (square hx) (sq_nonneg _))
  have u : numerator x ≤ 1/2 := (mul_le_of_le_one_right (mul_nonneg zero_le_two hx.1)
    (show 1-2*x^2 ≤ 1 by linarith only [sq_nonneg x])).trans (by linarith only [hx.2])
  have v := sub_nonneg.mpr ((product_strict B).monotoneOn (square hx) (square hy)
    (pow_le_pow_left₀ hx.1 e 2))
  have m := mul_le_mul u (denominator_gain B hx hy e) v (by norm_num)
  have n := mul_le_mul_of_nonneg_right (numerator_gain hx hy e) a.le
  have c := mul_le_mul_of_nonneg_right t (sub_nonneg.mpr e)
  have r : product B (y^2) ≤ 9/8 * product B 0 := by
    have y₂ := pow_le_pow_left₀ hy.1 hy.2 2
    nlinarith only [y₂,p,product_step B 0 (y^2),sq_nonneg (y^2)]
  have j := mul_le_mul_of_nonneg_right r (mul_nonneg (sub_nonneg.mpr e) a.le)
  have g : product B (y^2) * ((y-x) * product B (x^2)) ≤
      product B 0 * (numerator y*product B (x^2) - numerator x*product B (y^2)) := by
    exact j.trans (by
      rw [mul_comm (9/8:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [m,n,c]) (by linarith only [p]))
  rw [tangent,tangent,div_sub_div _ _ b.ne' a.ne',
    div_le_div_iff₀ (by linarith only [p]) (mul_pos b a)]
  linarith only [g]

theorem tangent_increasing (h : 1 ≤ B) : StrictMonoOn (tangent B) (Icc (0:ℝ) (1/4)) := by
  intro x hx y hy e
  have p := product_pos (one_pos.trans_le h) (u := 0) ⟨le_rfl,by norm_num⟩
  exact sub_pos.mp ((div_pos (sub_pos.mpr e) p).trans_le (tangent_gain h hx hy e.le))

theorem convex_signal (h : 1 ≤ B) : StrictConvexOn ℝ (Icc (0:ℝ) (1/4)) (signal B) := by
  have step {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1/4) (e : u < v) :
      ∃ c ∈ Ioo u v, tangent B c = (signal B v - signal B u)/(v-u) := by
    have r : Icc u v ⊆ Icc (0:ℝ) (1/4) := Icc_subset_Icc hu hv
    exact exists_hasDerivAt_eq_slope _ _ e
      (fun _ ht => (signal_derivative h (r ht)).continuousAt.continuousWithinAt)
      (fun _ ht => signal_derivative h (r (Ioo_subset_Icc_self ht)))
  apply strictConvexOn_of_slope_strict_mono_adjacent (convex_Icc _ _)
  intro x y z hx hz l r
  obtain ⟨u,hu,e⟩ := step hx.1 (r.le.trans hz.2) l
  obtain ⟨v,hv,f⟩ := step (hx.1.trans l.le) hz.2 r
  rw [← e,← f]
  exact tangent_increasing h ⟨hx.1.trans hu.1.le,hu.2.le.trans (r.le.trans hz.2)⟩
    ⟨(hx.1.trans l.le).trans hv.1.le,hv.2.le.trans hz.2⟩ (hu.2.trans hv.1)

theorem signal_zero (h : 1 ≤ B) : signal B 0 = 0 := by
  simpa [signal] using rise_zero (one_pos.trans_le h)

/-- A lower bound for the difference of two increments of equal length. -/
theorem shift_gain (h : 1 ≤ B) (hd : 0 ≤ d) (hx : 0 ≤ x) (ha : d+x ≤ 1/4) :
    d*x / product B 0 ≤ signal B (d+x)-signal B d-signal B x := by
  rcases hx.eq_or_lt with e|p
  · rw [← e,add_zero,mul_zero,zero_div,sub_self,signal_zero h,sub_zero]
  let F := fun z => signal B (d+z)-signal B z
  let G := fun z => tangent B (d+z)-tangent B z
  have j (z) (hz : z ∈ Icc (0:ℝ) x) : HasDerivAt F (G z) z := by
    have t : d+z ∈ Icc (0:ℝ) (1/4) := ⟨add_nonneg hd hz.1,(add_le_add le_rfl hz.2).trans ha⟩
    have v := (signal_derivative h t).comp z ((hasDerivAt_id' z).const_add d)
    rw [mul_one] at v
    exact v.sub (signal_derivative h ⟨hz.1,by linarith only [ha,hd,hz.2]⟩)
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope F G p
    (fun _ ht => (j _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => j _ (Ioo_subset_Icc_self ht))
  have w := tangent_gain h (x := z) (y := d+z)
    ⟨hz.1.le,by linarith only [ha,hd,hz.2]⟩
    ⟨add_nonneg hd hz.1.le,by linarith only [ha,hz.2]⟩
    (le_add_of_nonneg_left hd)
  rw [add_sub_cancel_right] at w
  have s := (le_div_iff₀ (sub_pos.mpr p)).mp (w.trans_eq e)
  simp only [F,sub_zero,add_zero,signal_zero h] at s
  rw [mul_div_right_comm]
  linarith only [s]

end Shape

section Slide

/-- Equal changes in the root produce a larger signal farther from zero. -/
theorem move_left (h : 1 ≤ B) (hx : 0 ≤ x) (hxy : x ≤ y) (hz : 0 ≤ z) (hy : y+z ≤ 1/4) :
    signal B (x+z) - signal B x ≤ signal B (y+z) - signal B y := by
  rcases hxy.eq_or_lt with e|p
  · rw [e]
  rcases hz.eq_or_lt with e|q
  · rw [← e];simp
  have f := (convex_signal h).convexOn
  have a : x ∈ Icc (0:ℝ) (1/4) := ⟨hx,by linarith only [hy,p,q]⟩
  have b : y+z ∈ Icc (0:ℝ) (1/4) := ⟨add_nonneg (hx.trans p.le) q.le,hy⟩
  have l := f.secant_mono_aux2 a b (lt_add_of_pos_right x q) (show x+z < y+z by linarith)
  have r := f.secant_mono_aux3 a b p (lt_add_of_pos_right y q)
  simpa only [add_sub_cancel_left,div_le_div_iff_of_pos_right q] using l.trans r

/-- Moving to the centre enlarges the inactive root from k d to d,
but shrinks the active increment from z to k z. Its squared increment
decreases, and concavity of the reading as a function of energy applies. -/
theorem rescale (h : 1 ≤ B) (hk : k ∈ Icc (0:ℝ) 1) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hx : d+k*z ≤ 1/4) (hy : k*d+z ≤ 1/4) :
    signal B (d+k*z) - signal B d ≤ signal B (k*d+z) - signal B (k*d) := by
  have p := one_pos.trans_le h
  let w := (d+k*z)^2
  let a := (k*d)^2
  let m := a + (w - d^2)
  have hw : w ∈ Icc (0:ℝ) (1/2) :=
    square ⟨add_nonneg hd (mul_nonneg hk.1 hz),hx⟩
  have hb := square (x := k*d+z) ⟨add_nonneg (mul_nonneg hk.1 hd) hz,hy⟩
  have f : a ≤ d^2 := pow_le_pow_left₀ (mul_nonneg hk.1 hd) (mul_le_of_le_one_left hd hk.2) 2
  have l : a ≤ m := le_add_of_nonneg_right (sub_nonneg.mpr
    (pow_le_pow_left₀ hd (le_add_of_nonneg_right (mul_nonneg hk.1 hz)) 2))
  have m₁ : m ≤ w := by unfold m;linarith only [f]
  have m₂ : m ≤ (k*d+z)^2 := by
    have e := pow_le_pow_left₀ (mul_nonneg hk.1 hz) (mul_le_of_le_one_left hz hk.2) 2
    unfold m a w
    linarith only [e]
  have left := gap_min p le_rfl hw.2 (show 0 ≤ a from sq_nonneg _) m₁ l
  rw [show w - (m-a) = d^2 by unfold m;ring] at left
  exact left.trans (sub_le_sub ((rise_strict p).monotoneOn
    ⟨(sq_nonneg _).trans l,m₁.trans hw.2⟩ hb m₂) le_rfl)

/-- Moving the lower of two roots down to the inactive threshold can
only weaken the detection of a prescribed difference after activation. -/
theorem clip (h : 1 ≤ B) (hd : d ∈ Icc (0:ℝ) R) (hr : R ≤ 1/4)
    (hx : 0 ≤ x) (hy : y ≤ R) (e : x ≤ y) :
    let z := max (y-d) 0 - max (x-d) 0
    0 ≤ z ∧ d+z ≤ R ∧
      signal B (d+z) - signal B d ≤ signal B y - signal B x := by
  have j := (increasing h).monotoneOn
  have hu : x ∈ Icc (0:ℝ) (1/4) := ⟨hx,e.trans (hy.trans hr)⟩
  have hv : y ∈ Icc (0:ℝ) (1/4) := ⟨hx.trans e,hy.trans hr⟩
  dsimp only
  rcases le_total y d with f|f
  · rw [max_eq_right (sub_nonpos.mpr f),max_eq_right (sub_nonpos.mpr (e.trans f)),
      sub_self,add_zero,sub_self]
    exact ⟨le_rfl,hd.2,sub_nonneg.mpr (j hu hv e)⟩
  rw [max_eq_left (sub_nonneg.mpr f)]
  rcases le_total x d with l|l
  · rw [max_eq_right (sub_nonpos.mpr l),sub_zero,add_sub_cancel]
    exact ⟨sub_nonneg.mpr f,hy,sub_le_sub le_rfl (j hu ⟨hd.1,hd.2.trans hr⟩ l)⟩
  rw [max_eq_left (sub_nonneg.mpr l),sub_sub_sub_cancel_right]
  have g := move_left h hd.1 l (sub_nonneg.mpr e)
    (by rw [add_sub_cancel]; exact hy.trans hr)
  rw [add_sub_cancel] at g
  exact ⟨sub_nonneg.mpr e,by linarith only [hy,l],g⟩

end Slide

section Sharp

theorem sharp (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) (hk : k ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc 0 ((k*R)^2)) (hv : v ∈ Icc 0 ((k*R)^2))
    (ha : |rise B v - rise B u| ≤ 2*η) :
    k * |max (Real.sqrt v-k*d) 0 - max (Real.sqrt u-k*d) 0| ≤ gap B R η d := by
  wlog e : u ≤ v generalizing u v
  · rw [abs_sub_comm]
    exact this hv hu (by rwa [abs_sub_comm]) (le_of_not_ge e)
  have hl := Real.sqrt_le_sqrt e
  have ht := (Real.sqrt_le_sqrt hv.2).trans_eq (Real.sqrt_sq (mul_nonneg hk.1 hr.1))
  have hp : k*R ≤ 1/4 := (mul_le_of_le_one_left hr.1 hk.2).trans hr.2
  have hw : k*d ∈ Icc 0 (k*R) :=
    ⟨mul_nonneg hk.1 hd.1,mul_le_mul_of_nonneg_left hd.2 hk.1⟩
  let z := max (Real.sqrt v-k*d) 0 - max (Real.sqrt u-k*d) 0
  obtain ⟨l,r,s⟩ := clip h hw hp (Real.sqrt_nonneg _) ht hl
  have hz : d+k*z ≤ R := by
    have j : z ≤ k*(R-d) := by rw [mul_sub];exact le_sub_iff_add_le'.mpr r
    have t := mul_le_of_le_one_left (sub_nonneg.mpr hd.2) hk.2
    exact le_sub_iff_add_le'.mp ((mul_le_of_le_one_left l hk.2).trans (j.trans t))
  rw [abs_of_nonneg l,gap_le_iff h hr he hd (mul_nonneg hk.1 l)]
  have g := (rescale h hk hd.1 l (hz.trans hr.2) (r.trans hp)).trans s
  rw [signal,signal,signal,signal,Real.sq_sqrt hu.1,Real.sq_sqrt hv.1] at g
  exact ⟨hz,g.trans (le_abs_self _ |>.trans ha)⟩

theorem attained (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) :
    let u := d^2
    let v := high B R η d
    u ∈ Icc 0 (R^2) ∧ v ∈ Icc 0 (R^2) ∧ |rise B v - rise B u| ≤ 2*η ∧
      max (Real.sqrt v-d) 0 - max (Real.sqrt u-d) 0 = gap B R η d := by
  have f : d^2 ∈ Icc 0 (R^2) := ⟨sq_nonneg _,pow_le_pow_left₀ hd.1 hd.2 2⟩
  obtain ⟨p,a⟩ := high_spec h hr he hd
  have t := Icc_subset_Icc_right (a := (0:ℝ)) (square hr).2
  have g : high B R η d ∈ Icc 0 (R^2) := ⟨f.1.trans p.1,p.2⟩
  refine ⟨f,g,?_,?_⟩
  · rwa [abs_of_nonneg (sub_nonneg.mpr ((rise_strict (one_pos.trans_le h)).monotoneOn
      (t f) (t g) p.1))]
  rw [Real.sqrt_sq hd.1,sub_self,max_self,sub_zero]
  exact max_eq_left (gap_range h hr he hd).1

theorem diameter (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) (D : ℝ) :
    (∀ k ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc 0 ((k*R)^2), ∀ v ∈ Icc 0 ((k*R)^2),
      |rise B v-rise B u| ≤ 2*η →
        k * |max (Real.sqrt v-k*d) 0 - max (Real.sqrt u-k*d) 0| ≤ D) ↔
    gap B R η d ≤ D := by
  constructor
  · intro hD
    obtain ⟨hu,hv,ha,x⟩ := attained h hr he hd
    have f := hD 1 ⟨zero_le_one,le_rfl⟩
    simp only [one_mul] at f
    exact (x.symm.le.trans (le_abs_self _)).trans (f _ hu _ hv ha)
  exact fun hd' _ hk _ hu _ hv ha => (sharp h hr he hd hk hu hv ha).trans hd'

end Sharp

section Monotonicity

theorem ceiling (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) :
    gap B R η d = R-d ↔ signal B R - signal B d ≤ 2*η := by
  rw [le_antisymm_iff,and_iff_right (gap_range h hr he hd).2,
    gap_le_iff h hr he hd (sub_nonneg.mpr hd.2),add_sub_cancel,and_iff_right le_rfl]
  rfl

theorem zero_error (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (hd : d ∈ Icc 0 R) :
    gap B R 0 d = 0 := by
  have p := one_pos.trans_le h
  have v := square (Icc_subset_Icc_right hr.2 hd)
  have t := (rise_strict p).monotoneOn v (square hr) (pow_le_pow_left₀ hd.1 hd.2 2)
  rw [gap,high,mul_zero,add_zero,min_eq_right t,raw_rise p v,Real.sqrt_sq hd.1,sub_self]

theorem gap_anti (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η) :
    AntitoneOn (gap B R η) (Icc 0 R) := by
  intro x hx y hy e
  have p := (gap_range h hr he hy).1
  obtain ⟨a,b⟩ := (gap_le_iff h hr he hy p).mp le_rfl
  exact (gap_le_iff h hr he hx p).mpr ⟨(add_le_add e le_rfl).trans a,
    (move_left h hx.1 e p (a.trans hr.2)).trans b⟩

theorem square_open (hr : R ∈ Icc (0:ℝ) (1/4)) : R^2 ∈ Ico (0:ℝ) (1/2) :=
  ⟨sq_nonneg _,(pow_le_pow_left₀ hr.1 hr.2 2).trans_lt (by norm_num)⟩

theorem increment_bound (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) :
    high B R η d - d^2 ≤ 2*η / Entropy.slope B (R^2) := by
  have p := one_pos.trans_le h
  obtain ⟨t,g⟩ := high_spec h hr he hd
  have a := ordered_bounds p (square hr).2
    ⟨sq_nonneg d,pow_le_pow_left₀ hd.1 hd.2 2⟩ ⟨(sq_nonneg d).trans t.1,t.2⟩ t.1
  rw [le_div_iff₀ (slope_pos p (square_open hr)),mul_comm]
  exact a.1.trans g

theorem split_energy (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) :
    high B R η d - d^2 = (2*d+gap B R η d)*gap B R η d := by
  have p := Real.sq_sqrt ((sq_nonneg d).trans (high_spec h hr he hd).1.1)
  unfold gap
  linarith only [p]

theorem scaled_bound (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) :
    gap B R η d ≤ Real.sqrt (2*η / Entropy.slope B (R^2)) ∧
    d * gap B R η d ≤ η / Entropy.slope B (R^2) := by
  have t := (gap_range h hr he hd).1
  have s := increment_bound h hr he hd
  rw [split_energy h hr he hd, mul_div_assoc] at s
  have p := slope_pos (one_pos.trans_le h) (square_open hr)
  constructor
  · rw [Real.le_sqrt t (by positivity),mul_div_assoc]
    linarith only [s,mul_nonneg hd.1 t]
  linarith only [s,sq_nonneg (gap B R η d)]

end Monotonicity

section Generic

section Varying

variable {ι : Type*} {l : Filter ι} {D E : ι → ℝ}

/-- The energy expansion is uniform in the sense of arbitrary
convergent parameter nets, including an activation point tending to zero. -/
theorem high_limit (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4))
    (ht : Tendsto D l (𝓝 d)) (he : Tendsto E l (𝓝[>] (0:ℝ)))
    (hs : ∀ᶠ i in l, D i ∈ Icc 0 R) :
    Tendsto (fun i => high B R (E i) (D i)) l (𝓝 (d^2)) := by
  have ev := tendsto_nhdsWithin_iff.mp he
  have top : Tendsto (fun i => D i ^ 2 + 2 * E i / Entropy.slope B (R^2)) l (𝓝 (d^2)) := by
    simpa only [mul_zero,zero_div,add_zero] using
      (ht.pow 2).add ((ev.1.const_mul 2).div_const (Entropy.slope B (R^2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht.pow 2) top ?_ ?_
  · filter_upwards [hs,ev.2] with i hi ei
    exact (high_spec h hr (show 0 < E i from ei).le hi).1.1
  filter_upwards [hs,ev.2] with i hi ei
  exact sub_le_iff_le_add'.mp (increment_bound h hr (show 0 < E i from ei).le hi)

theorem energy_rate (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (hd : d ∈ Ico 0 R)
    (ht : Tendsto D l (𝓝 d)) (he : Tendsto E l (𝓝[>] (0:ℝ)))
    (hs : ∀ᶠ i in l, D i ∈ Icc 0 R) :
    Tendsto (fun i => (high B R (E i) (D i) - D i ^ 2) / E i) l
      (𝓝 (2 / Entropy.slope B (d^2))) := by
  have p := one_pos.trans_le h
  have a : d ∈ Icc (0:ℝ) (1/4) := ⟨hd.1,hd.2.le.trans hr.2⟩
  have e := tendsto_nhdsWithin_iff.mp he
  have b := (((signal_derivative h a).continuousAt.tendsto.comp ht).add
    (e.1.const_mul 2))
  rw [mul_zero,add_zero] at b
  have z := b.eventually (gt_mem_nhds (increasing h a hr hd.2))
  have t := slope_pos p (square_open a)
  have c := (slope_cont p (square a)).tendsto
  have r := (tendsto_const_nhds (x := (2:ℝ))).div (c.comp (ht.pow 2)) t.ne'
  have s := (tendsto_const_nhds (x := (2:ℝ))).div
    (c.comp (high_limit h hr ht he hs)) t.ne'
  have bounds : ∀ᶠ i in l,
      (2 / Entropy.slope B (D i ^ 2) ≤ (high B R (E i) (D i) - D i ^ 2) / E i) ∧
      ((high B R (E i) (D i) - D i ^ 2) / E i ≤ 2 / Entropy.slope B (high B R (E i) (D i))) := by
    filter_upwards [hs,e.2,z] with i hi ei zi
    have f : 0 < E i := ei
    have j := Icc_subset_Icc_right hr.2 hi
    obtain ⟨w,v⟩ := high_reading h hr f.le hi
    rw [min_eq_right (show rise B (D i ^ 2) + 2*E i ≤ rise B (R^2) from le_of_lt zi)] at v
    have k : high B R (E i) (D i) ∈ Ico (0:ℝ) (1/2) :=
      ⟨(sq_nonneg _).trans w.1,w.2.trans_lt (square_open hr).2⟩
    have u := secant p (square j) (Ico_subset_Icc_self k)
    rw [v] at u
    rw [div_le_div_iff₀ (slope_pos p (square_open j)) f,
      div_le_div_iff₀ f (slope_pos p k)]
    constructor <;> linarith only [u.1,u.2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' r s
    (bounds.mono fun _ j => j.1) (bounds.mono fun _ j => j.2)

end Varying

end Generic

section Transition

section Varying

variable {ι : Type*} {l : Filter ι} {D E : ι → ℝ}

/-- Positive delays give a linear small-noise law. -/
theorem positive_rate (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (hd : d ∈ Ioo 0 R)
    (ht : Tendsto D l (𝓝 d)) (he : Tendsto E l (𝓝[>] (0:ℝ)))
    (hs : ∀ᶠ i in l, D i ∈ Icc 0 R) :
    Tendsto (fun i => gap B R (E i) (D i) / E i) l
      (𝓝 (1 / (d * Entropy.slope B (d^2)))) := by
  have t := energy_rate h hr ⟨hd.1.le,hd.2⟩ ht he hs
  have p := (high_limit h hr ht he hs).sqrt.add ht
  rw [Real.sqrt_sq hd.1.le] at p
  have q := t.div p (add_pos hd.1 hd.1).ne'
  have f := slope_pos (one_pos.trans_le h)
    (square_open (R := d) ⟨hd.1.le,hd.2.le.trans hr.2⟩)
  have eq : 2 / Entropy.slope B (d^2) / (d+d) = 1 / (d * Entropy.slope B (d^2)) := by
    rw [← two_mul]
    field_simp [hd.1.ne']
    ring
  rw [eq] at q
  apply q.congr'
  filter_upwards [hs,(tendsto_nhdsWithin_iff.mp he).2, ht.eventually (lt_mem_nhds hd.1)]
    with i hi ei j
  have v : 0 < D i := j
  have b := Real.sq_sqrt ((sq_nonneg _).trans (high_spec h hr (show 0 < E i from ei).le hi).1.1)
  have w : Real.sqrt (high B R (E i) (D i)) + D i ≠ 0 := by positivity
  simp only [Pi.div_apply,gap]
  rw [div_eq_iff w]
  rw [div_mul_eq_mul_div]
  congr 1
  linarith only [b]

/-- The crossover profile includes both zero and nonzero scaled delays. -/
theorem transition (h : 1 ≤ B) (hr : R ∈ Ioc (0:ℝ) (1/4))
    (he : Tendsto E l (𝓝[>] (0:ℝ))) (hs : ∀ᶠ i in l, D i ∈ Icc 0 R)
    (hz : Tendsto (fun i => D i / Real.sqrt (E i)) l (𝓝 z)) :
    Tendsto (fun i => gap B R (E i) (D i) / Real.sqrt (E i)) l
      (𝓝 (Real.sqrt (z^2 + 2*B*(B+1)) - z)) := by
  have e := tendsto_nhdsWithin_iff.mp he
  have d₀ : Tendsto D l (𝓝 0) := by
    have t := hz.mul e.1.sqrt
    rw [Real.sqrt_zero,mul_zero] at t
    apply t.congr'
    filter_upwards [e.2] with i hi
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (show 0 < E i from hi)).ne'
  have g := energy_rate h ⟨hr.1.le,hr.2⟩ ⟨le_rfl,hr.1⟩ d₀ he hs
  have v : 2 / Entropy.slope B ((0:ℝ)^2) = 2*B*(B+1) := by
    simp [Entropy.slope,product_zero,div_eq_mul_inv]
    ring
  rw [v] at g
  apply (((hz.pow 2).add g).sqrt.sub hz).congr'
  filter_upwards [e.2,hs] with i hi hD
  have hp : 0 < E i := hi
  have p := (sq_nonneg _).trans (high_spec h ⟨hr.1.le,hr.2⟩ hp.le hD).1.1
  rw [gap,sub_div (Real.sqrt _) (D i),div_pow,Real.sq_sqrt hp.le,← add_div,add_sub_cancel,
    Real.sqrt_div p]

end Varying

theorem zero_rate (h : 1 ≤ B) (hr : R ∈ Ioc (0:ℝ) (1/4)) :
    Tendsto (fun η => gap B R η 0 / Real.sqrt η) (𝓝[>] (0:ℝ))
      (𝓝 (Real.sqrt (2*B*(B+1)))) := by
  have e := transition h hr (D := fun _ : ℝ => 0) (E := fun η => η)
    (z := 0) tendsto_id (Eventually.of_forall fun _ => ⟨le_rfl,hr.1.le⟩)
    (by simp)
  simpa using e

end Transition

section TightBound

variable {V C K : ℝ}

theorem ratio (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) :
    Entropy.slope B 0 ≤ 5/4 * Entropy.slope B (R^2) := by
  have p := one_pos.trans_le h
  have a := product_pos p (square hr)
  have b := product_pos p (u := 0) ⟨le_rfl,by norm_num⟩
  have c : 2 ≤ product B 0 := by rw [product_zero];nlinarith only [h,sq_nonneg (B-1)]
  have v := pow_le_pow_left₀ hr.1 hr.2 2
  have t := mul_le_mul_of_nonneg_right v b.le
  rw [Entropy.slope,Entropy.slope,← mul_div_assoc,div_le_div_iff₀ b a]
  linarith only [c,v,t,product_step B 0 (R^2),sq_nonneg (R^2)]

theorem compare_increments (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4))
    (hu : u ∈ Icc 0 (R^2)) (hv : v ∈ Icc 0 (R^2)) (hx : x ∈ Icc 0 (R^2))
    (hy : y ∈ Icc 0 (R^2)) (ex : x ≤ y) (q : rise B v - rise B u ≤ rise B y - rise B x) :
    v-u ≤ 5/4*(y-x) := by
  rcases le_total v u with e|e
  · exact (sub_nonpos.mpr e).trans (mul_nonneg (by norm_num) (sub_nonneg.mpr ex))
  have p := one_pos.trans_le h
  have j := (ordered_bounds p (square hr).2 hu hv e).1
  have w := (ordered_bounds p (square hr).2 hx hy ex).2
  have i := mul_le_mul_of_nonneg_right (ratio h hr) (sub_nonneg.mpr ex)
  apply le_of_mul_le_mul_left _ (slope_pos p (square_open hr))
  linarith only [j,w,i,q]

theorem increment_pair (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) :
    let m := gap B R η 0
    let g := gap B R η d
    (d+g)^2-m^2 ≤ 5/4*d^2 ∧ (d+g)^2-d^2 ≤ 5/4*m^2 := by
  have s : (0:ℝ) ∈ Icc 0 R := ⟨le_rfl,hr.1⟩
  have l := high_reading h hr he s
  have r := high_reading h hr he hd
  have p : (0:ℝ) ∈ Icc 0 (R^2) := ⟨le_rfl,sq_nonneg _⟩
  have i : d^2 ∈ Icc 0 (R^2) := ⟨sq_nonneg _,pow_le_pow_left₀ hd.1 hd.2 2⟩
  have v : high B R η d ∈ Icc 0 (R^2) := ⟨i.1.trans r.1.1,r.1.2⟩
  have u : high B R η 0 ∈ Icc 0 (R^2) := ⟨(sq_nonneg _).trans l.1.1,l.1.2⟩
  have q : rise B (high B R η d) - rise B (high B R η 0) ≤ rise B (d^2)-rise B 0 := by
    rw [l.2,r.2,show (0:ℝ)^2=0 by norm_num]
    have k := (rise_strict (one_pos.trans_le h)).monotoneOn
      (Icc_subset_Icc_right (square hr).2 p) (Icc_subset_Icc_right (square hr).2 i) i.1
    apply sub_le_iff_le_add.mpr
    rcases min_choice (rise B (R^2)) (rise B 0+2*η) with e|e
    · rw [e]
      exact (min_le_left _ _).trans (by linarith only [k])
    rw [e]
    exact (min_le_right _ _).trans (by linarith)
  have m := compare_increments h hr u v p i i.1 q
  have g := compare_increments h hr i v p u u.1 (by linarith only [q])
  dsimp only [gap]
  rw [add_sub_cancel,sub_zero,Real.sq_sqrt u.1,Real.sq_sqrt v.1]
  exact ⟨by simpa only [sub_zero] using m, by simpa only [sub_zero] using g⟩

theorem reciprocal {m g : ℝ} (hd : 0 ≤ d) (hm : 0 ≤ m)
    (a : (d+g)^2-m^2 ≤ 5/4*d^2) (b : (d+g)^2-d^2 ≤ 5/4*m^2) :
    (d+m)*g ≤ m^2 := by
  by_contra! p
  have s : m^2 + d*(d+m) < (d+g)*(d+m) := by linarith only [p]
  have t := pow_lt_pow_left₀ s (add_nonneg (sq_nonneg _) (mul_nonneg hd (add_nonneg hd hm)))
    (by norm_num : (2:ℕ) ≠ 0)
  rcases le_total d m with e|e
  · have q := mul_le_mul_of_nonneg_right a (sq_nonneg (d+m))
    have k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg hd hm)
      (show d+m ≤ 2*m by linarith only [e]) 2) (sq_nonneg d)
    linarith only [q,k,t]
  have q := mul_le_mul_of_nonneg_right b (sq_nonneg (d+m))
  have k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg hd hm)
    (show d+m ≤ 2*d by linarith only [e]) 2) (sq_nonneg m)
  linarith only [q,k,t]

theorem gap_tight (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) :
    (d + gap B R η 0)*gap B R η d ≤ (gap B R η 0)^2 :=
  reciprocal hd.1 (gap_range h hr he ⟨le_rfl,hr.1⟩).1
    (increment_pair h hr he hd).1 (increment_pair h hr he hd).2

theorem weighted_tight (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) (hK : 0 ≤ K) (hc : K*gap B R η 0 ≤ C) (hv : V ≤ C+K*d) :
    V*gap B R η d ≤ C*gap B R η 0 := by
  have p := (gap_range h hr he hd).1
  have q := sub_nonneg.mpr (gap_anti h hr he ⟨le_rfl,hr.1⟩ hd hd.1)
  linarith only [mul_le_mul_of_nonneg_left (gap_tight h hr he hd) hK,
    mul_le_mul_of_nonneg_right hc q,mul_le_mul_of_nonneg_right hv p]

end TightBound

section ClockPower

variable {t T : ℝ}

def clock (t : ℝ) := (1/4)*t^2/(1+t^2)
def rate (t : ℝ) := t/(2*(1+t^2)^2)
def weight (T : ℝ) := (1+T^2)^2/(2*T)

theorem clock_range (t : ℝ) : clock t ∈ Ico (0:ℝ) (1/4) := by
  unfold clock
  exact ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem clock_pos (hT : 0 < T) : 0 < clock T := by unfold clock;positivity

theorem rate_pos (hT : 0 < T) : 0 < rate T := by unfold rate;positivity

theorem weight_pos (hT : 0 < T) : 0 < weight T := by unfold weight;positivity

theorem clock_step (t T : ℝ) :
    clock T - clock t = (T-t)*(T+t)/(4*(1+t^2)*(1+T^2)) := by
  unfold clock
  have a : 0 < 1+t^2 := by positivity
  have b : 0 < 1+T^2 := by positivity
  field_simp
  ring

theorem clock_strict : StrictMonoOn clock (Ici (0:ℝ)) := by
  intro t ht T _ e
  have a : 0 ≤ t := ht
  have b := a.trans_lt e
  rw [← sub_pos,clock_step]
  exact div_pos (mul_pos (sub_pos.mpr e) (by positivity)) (by positivity)

theorem clock_lag (ht : t ∈ Icc 0 T) : clock T - clock t ∈ Icc 0 (clock T) :=
  ⟨sub_nonneg.mpr (clock_strict.monotoneOn ht.1 (ht.1.trans ht.2) ht.2),
    sub_le_self _ (clock_range t).1⟩

theorem clock_derivative (t : ℝ) : HasDerivAt clock (rate t) t := by
  have e := (hasDerivAt_id' t).pow 2
  refine ((e.const_mul (1/4)).div (e.const_add 1) (by dsimp;positivity)).congr_deriv ?_
  dsimp [rate]
  field_simp
  ring

theorem rate_derivative (t : ℝ) : HasDerivAt rate ((1-3*t^2)/(2*(1+t^2)^3)) t := by
  have e := hasDerivAt_id' t
  refine (e.div ((((e.pow 2).const_add 1).pow 2).const_mul 2)
    (by dsimp;positivity)).congr_deriv ?_
  dsimp only
  have v : 0 < 1+t^2 := by positivity
  field_simp
  ring

theorem rate_drop (e : t ≤ T) : rate t ≤ rate T + (T-t)/8 := by
  have f (u : ℝ) : HasDerivAt (fun a => rate a + a/8)
      ((u^2-1)^2*(u^2+5)/(8*(1+u^2)^3)) u := by
    refine ((rate_derivative u).add ((hasDerivAt_id' u).div_const 8)).congr_deriv ?_
    have p : 0 < 1+u^2 := by positivity
    field_simp
    ring
  have g := monotone_of_hasDerivAt_nonneg f (by intro x;dsimp;positivity)
  have u : rate t + t/8 ≤ rate T + T/8 := g e
  linarith only [u]

theorem weighted_clock (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    rate t ≤ rate T + weight T*(clock T-clock t) := by
  refine (rate_drop ht.2).trans (add_le_add le_rfl ?_)
  rw [clock_step,weight]
  have p : 0 < 1+T^2 := by positivity
  have q : 0 < 1+t^2 := by positivity
  have u := add_le_add (le_refl (1:ℝ)) (pow_le_pow_left₀ ht.1 ht.2 2)
  have v := mul_le_mul (le_add_of_nonneg_right ht.1) u q.le (hT.le.trans (le_add_of_nonneg_right ht.1))
  have j := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr ht.2)
  rw [div_mul_div_comm,div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right j p.le]

end ClockPower

section ClockWeight

variable {t T K : ℝ}

/-- The critical time for the steepest drop of the rate per unit
of clock advance. -/
def turn : ℝ := Real.sqrt (1+2*Real.sqrt 3/3)
def universal : ℝ := Real.sqrt (6*Real.sqrt 3-9)

theorem turn_pos : 0 < turn := by unfold turn;positivity

theorem turn_square : turn^2 = 1+2*Real.sqrt 3/3 := Real.sq_sqrt (by positivity)

theorem universal_value : universal = Real.sqrt 3 / turn := by
  have w : (6*Real.sqrt 3-9)*turn^2 = 3 := by
    rw [turn_square]
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have a : 0 < 6*Real.sqrt 3-9 :=
    pos_of_mul_pos_left (w.symm ▸ (by norm_num : (0:ℝ) < 3)) (sq_nonneg _)
  rw [universal,Real.sqrt_eq_iff_eq_sq a.le (div_nonneg (Real.sqrt_nonneg _) turn_pos.le),
    div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact (eq_div_iff (pow_pos turn_pos 2).ne').mpr w

theorem universal_pos : 0 < universal := by rw [universal_value];exact div_pos (by positivity) turn_pos

def price (K t : ℝ) := 1-3*t^2 + K*t*(1+t^2)

theorem factor (t : ℝ) :
    turn^2 * price universal t = (t-turn)^2 * (1+Real.sqrt 3*t*turn) := by
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h : (2*Real.sqrt 3-3)*turn^2 = 1 := by rw [turn_square];linarith only [r]
  have f : Real.sqrt 3 * turn^2 = Real.sqrt 3 + 2 := by rw [turn_square];linarith only [r]
  rw [price,universal_value]
  have m := turn_pos.ne'
  field_simp
  linarith only [congrArg (· * (t^2*turn)) h,congrArg (· * (t*turn^2)) f]

theorem corr_deriv (K t : ℝ) : HasDerivAt (fun a => rate a + K*clock a)
    (price K t / (2*(1+t^2)^3)) t := by
  refine ((rate_derivative t).add ((clock_derivative t).const_mul K)).congr_deriv ?_
  unfold price rate
  have p : 0 < 1+t^2 := by positivity
  field_simp
  ring

theorem rate_clock (hK : ∀ x ∈ Ioo 0 T, 0 ≤ price K x) (ht : t ∈ Icc 0 T) :
    rate t ≤ rate T + K*(clock T-clock t) := by
  have hm : MonotoneOn (fun x => rate x + K * clock x) (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => price K x / (2*(1+x^2)^3))
      (convex_Icc _ _) (fun x _ => (corr_deriv _ x).continuousAt.continuousWithinAt)
      (fun x _ => (corr_deriv _ x).hasDerivWithinAt)
    rw [interior_Icc]
    exact fun x hx => div_nonneg (hK x hx) (by positivity)
  have j := hm ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
  dsimp only at j
  linarith only [j]

theorem uniform_clock (ht : t ∈ Icc 0 T) :
    rate t ≤ rate T + universal*(clock T-clock t) := by
  refine rate_clock (fun x hx => ?_) ht
  apply nonneg_of_mul_nonneg_right _ (pow_pos turn_pos 2)
  rw [factor]
  have a := hx.1
  have b := turn_pos
  positivity

theorem best_uniform (K : ℝ) :
    (∀ T, ∀ t ∈ Icc 0 T, rate t ≤ rate T + K*(clock T-clock t)) ↔ universal ≤ K := by
  refine ⟨fun e => ?_,fun h _ _ ht => (uniform_clock ht).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (clock_lag ht).1))⟩
  have l := (hasDerivAt_iff_tendsto_slope.mp (corr_deriv K turn)).mono_left
    (nhdsLT_le_nhdsNE _)
  have v : 0 ≤ price K turn / (2*(1+turn^2)^3) := by
    apply ge_of_tendsto l
    filter_upwards [Ioo_mem_nhdsLT turn_pos] with t ht
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (by linarith only [e turn t ⟨ht.1.le,ht.2.le⟩])
      (sub_nonpos.mpr ht.2.le)
  have h := (le_div_iff₀ (by positivity : 0 < 2*(1+turn^2)^3)).mp v
  rw [zero_mul] at h
  have p : price universal turn = 0 := by
    have a := factor turn
    rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at a
    exact (mul_eq_zero.mp a).resolve_left (pow_pos turn_pos 2).ne'
  have w := turn_pos
  apply le_of_mul_le_mul_right _ (show 0 < turn*(1+turn^2) by positivity)
  unfold price at h p
  linarith only [h,p]

end ClockWeight

section PeakPower

variable {t T : ℝ}

theorem clock_box (T : ℝ) : clock T ∈ Icc (0:ℝ) (1/4) :=
  Ico_subset_Icc_self (clock_range T)

theorem peak (h : 1 ≤ B) (hT : 0 < T) (he : 0 ≤ η)
    (hc : min (weight T) universal * gap B (clock T) η 0 ≤ rate T)
    (ht : t ∈ Icc 0 T) :
    rate t * gap B (clock T) η (clock T-clock t) ≤ rate T*gap B (clock T) η 0 := by
  apply weighted_tight h (clock_box T) he (clock_lag ht)
    (le_min (weight_pos hT).le universal_pos.le) hc
  rw [min_mul_of_nonneg _ _ (clock_lag ht).1,add_min]
  exact le_min (weighted_clock hT ht) (uniform_clock ht)

theorem peak_eventually (h : 1 ≤ B) (hT : 0 < T) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ t ∈ Icc 0 T,
      rate t * gap B (clock T) η (clock T-clock t) ≤ rate T*gap B (clock T) η 0 := by
  have g : Tendsto (fun η => gap B (clock T) η 0) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have v := high_limit h (clock_box T) (D := fun _ : ℝ => 0)
      (d := 0) tendsto_const_nhds (E := id) tendsto_id
      (Eventually.of_forall fun _ => ⟨le_rfl,(clock_range T).1⟩)
    simpa [gap] using v.sqrt
  have r := g.const_mul (min (weight T) universal)
  rw [mul_zero] at r
  filter_upwards [self_mem_nhdsWithin, r.eventually (gt_mem_nhds (rate_pos hT))] with η he hη
  exact fun _ ht => peak h hT (show 0 < η from he).le (le_of_lt hη) ht

theorem peak_rate (h : 1 ≤ B) (hT : 0 < T) :
    Tendsto (fun η => rate T * gap B (clock T) η 0 / Real.sqrt η) (𝓝[>] (0:ℝ))
      (𝓝 (rate T * Real.sqrt (2*B*(B+1)))) := by
  simpa only [mul_div_assoc] using (zero_rate h ⟨clock_pos hT,(clock_box T).2⟩).const_mul (rate T)

theorem high_mono (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η) :
    MonotoneOn (high B R η) (Icc 0 R) := by
  intro x hx y hy e
  obtain ⟨s,a⟩ := high_reading h hr he hx
  obtain ⟨t,b⟩ := high_reading h hr he hy
  have p := one_pos.trans_le h
  have g := rise_strict p
  have r := square hr
  rw [← g.le_iff_le ⟨(sq_nonneg _).trans s.1,s.2.trans r.2⟩
    ⟨(sq_nonneg _).trans t.1,t.2.trans r.2⟩,a,b]
  have j := Icc_subset_Icc_right (a := (0:ℝ)) hr.2
  exact min_le_min le_rfl (add_le_add ((increasing h).monotoneOn (j hx) (j hy) e) le_rfl)

theorem gap_floor (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hd : d ∈ Icc 0 R) :
    gap B R η 0 - d ≤ gap B R η d := by
  rw [gap,gap,sub_zero]
  exact sub_le_sub (Real.sqrt_le_sqrt (high_mono h hr he ⟨le_rfl,hr.1⟩ hd hd.1)) le_rfl

end PeakPower

section Turn

variable {t T : ℝ}

def decline (T : ℝ) := (3*T^2-1)/(T*(1+T^2))

theorem boundary_price (hT : 0 < T) (t : ℝ) :
    price (decline T) t * (T*(1+T^2)) =
      (T-t) * (1+T^2+4*T*t+t^2-3*(T*t)^2) := by
  unfold price decline
  have h : 0 < 1+T^2 := by positivity
  field_simp
  ring

theorem decline_clock (hT : 0 < T) (hu : T ≤ turn) (ht : t ∈ Icc 0 T) :
    rate t ≤ rate T + decline T * (clock T-clock t) := by
  apply rate_clock _ ht
  intro y hy
  apply nonneg_of_mul_nonneg_left _ (show 0 < T*(1+T^2) by positivity)
  rw [boundary_price hT]
  have hy' := mul_nonneg hT.le hy.1.le
  have e : T*y ≤ turn^2 := (mul_le_mul_of_nonneg_left hy.2.le hT.le).trans
    (by rw [← sq];exact pow_le_pow_left₀ hT.le hu 2)
  have b : 3*turn^2 ≥ 6 := by
    rw [turn_square]
    have p : 3/2 ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [p]
  have q : 1+6*turn^2-3*(turn^2)^2 = 0 := by
    rw [turn_square]
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have j := mul_nonneg (sub_nonneg.mpr e)
    (show 0 ≤ 3*(turn^2+T*y)-6 by linarith only [hy',b])
  exact mul_nonneg (sub_nonneg.mpr hy.2.le) (by linarith only [q,j,sq_nonneg (T-y)])

def cost (B T η t : ℝ) := rate t * gap B (clock T) η (clock T - clock t)

theorem endpoint (B T η : ℝ) : cost B T η T = rate T * gap B (clock T) η 0 := by
  rw [cost,sub_self]

theorem necessary (h : 1 ≤ B) (hT : 0 < T) (he : 0 ≤ η)
    (hm : ∀ t ∈ Icc 0 T, cost B T η t ≤ cost B T η T) :
    decline T * gap B (clock T) η 0 ≤ rate T := by
  let m := gap B (clock T) η 0
  let F := fun t => rate t * (m - (clock T - clock t))
  have f : F T = cost B T η T := by rw [endpoint];simp [F,m]
  have b : 0 < 1+T^2 := by positivity
  have j : HasDerivAt F ((rate T-decline T*m)*rate T) T := by
    refine ((rate_derivative T).mul (((clock_derivative T).const_sub (clock T)).const_sub m)).congr_deriv ?_
    rw [sub_self,sub_zero,neg_neg]
    unfold rate decline
    field_simp
    ring
  have v : 0 ≤ (rate T-decline T*m)*rate T := by
    apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp j).mono_left (nhdsLT_le_nhdsNE T))
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    have a : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have u := mul_le_mul_of_nonneg_left (gap_floor h (clock_box T) he (clock_lag a)) (rate_pos ht.1).le
    rw [slope_def_field,f]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (u.trans (hm t a))) (sub_nonpos.mpr ht.2.le)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left v (rate_pos hT))

theorem peak_iff (h : 1 ≤ B) (hT : 0 < T) (hu : T ≤ turn) (he : 0 ≤ η) :
    (∀ t ∈ Icc 0 T, cost B T η t ≤ cost B T η T) ↔
      decline T * gap B (clock T) η 0 ≤ rate T := by
  refine ⟨necessary h hT he,fun w t ht => ?_⟩
  let K := max (decline T) 0
  have q := clock_lag ht
  have p : K * gap B (clock T) η 0 ≤ rate T := by
    have g := (gap_range h (clock_box T) he ⟨le_rfl,(clock_pos hT).le⟩).1
    rw [show K = max _ _ from rfl,max_mul_of_nonneg _ _ g,zero_mul]
    exact max_le w (rate_pos hT).le
  rw [endpoint,cost]
  exact weighted_tight h (clock_box T) he q (le_max_right _ _) p
    ((decline_clock hT hu ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_max_left _ _) q.1)))

end Turn

section Universal

variable {t T : ℝ}

theorem unit_le_turn : 1 ≤ turn := by
  rw [turn]
  exact (Real.le_sqrt zero_le_one (by positivity)).mpr (by simp;positivity)

theorem full_iff (hT : 0 < T) : decline T * clock T ≤ rate T ↔ T ≤ 1 := by
  have p : 0 < 1+T^2 := by positivity
  have id : decline T * clock T - rate T = 3*T*(T^2-1)/(4*(1+T^2)^2) := by
    unfold decline clock rate
    field_simp
    ring
  rw [← sub_nonpos,id,div_le_iff₀ (by positivity),zero_mul]
  constructor
  · intro e
    by_contra! hu
    exact (not_le.mpr (mul_pos (by positivity) (by nlinarith only [hu]))) e
  exact fun hu => mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith only [hT,hu])

theorem early (h : 1 ≤ B) (hT : 0 < T) (hu : T ≤ 1) (he : 0 ≤ η)
    (ht : t ∈ Icc 0 T) : cost B T η t ≤ cost B T η T := by
  apply (peak_iff h hT (hu.trans unit_le_turn) he).mpr _ t ht
  have g := gap_range h (clock_box T) he ⟨le_rfl,(clock_pos hT).le⟩
  rcases le_total 0 (decline T) with a | a
  · exact (mul_le_mul_of_nonneg_left (g.2.trans_eq (sub_zero _)) a).trans ((full_iff hT).mpr hu)
  exact (mul_nonpos_of_nonpos_of_nonneg a g.1).trans (rate_pos hT).le

theorem all_noise (h : 1 ≤ B) (hT : 0 < T) :
    (∀ η, 0 ≤ η → ∀ t ∈ Icc 0 T, cost B T η t ≤ cost B T η T) ↔ T ≤ 1 := by
  refine ⟨fun e => ?_,fun hu _ he _ ht => early h hT hu he ht⟩
  have p : 0 ≤ signal B (clock T) := (signal_zero h).symm.le.trans
    ((increasing h).monotoneOn ⟨le_rfl,by norm_num⟩ (clock_box T) (clock_pos hT).le)
  have a : 0 ≤ signal B (clock T)/2 := by positivity
  have k := necessary h hT a (e _ a)
  have v := ceiling h (clock_box T) a ⟨le_rfl,(clock_pos hT).le⟩
  rw [signal_zero h,sub_zero,sub_zero,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at v
  rw [v.mpr le_rfl] at k
  exact (full_iff hT).mp k

theorem unit_peak (h : 1 ≤ B) (he : 0 ≤ η) (ht : t ∈ Icc 0 1) :
    rate t * gap B (1/8) η (1/8-clock t) ≤ (1/8)*gap B (1/8) η 0 := by
  have p := early h zero_lt_one le_rfl he ht
  rw [endpoint,cost,show clock 1 = 1/8 by norm_num [clock],show rate 1 = 1/8 by norm_num [rate]] at p
  exact p

end Universal

section Threshold

variable {t T : ℝ}

theorem endpoint_le (h : 1 ≤ B) (hr : R ∈ Icc (0:ℝ) (1/4)) (he : 0 ≤ η)
    (hx : x ∈ Ico 0 R) : gap B R η 0 ≤ x ↔ 2*η ≤ signal B x := by
  have mem : (0:ℝ) ∈ Icc 0 R := ⟨le_rfl,hr.1⟩
  have t := high_reading h hr he mem
  have g := gap_range h hr he mem
  rw [sub_zero] at g
  have v : signal B (gap B R η 0) = min (signal B R) (2*η) := by
    have w : gap B R η 0 ^ 2 = high B R η 0 := by
      rw [gap,sub_zero,Real.sq_sqrt ((sq_nonneg _).trans t.1.1)]
    rw [signal,w,t.2,show rise B ((0:ℝ)^2) = 0 from signal_zero h,zero_add]
    rfl
  have ex : x ∈ Icc (0:ℝ) (1/4) := ⟨hx.1,hx.2.le.trans hr.2⟩
  rw [← (increasing h).le_iff_le (Icc_subset_Icc_right hr.2 g) ex,v,min_le_iff,
    or_iff_right (not_le.mpr (increasing h ex hr hx.2))]

theorem decline_pos (hl : 1 < T) : 0 < decline T := by
  have hT := zero_lt_one.trans hl
  exact div_pos (by nlinarith only [hl]) (by positivity)

/-- Largest admissible value of the endpoint gap when the horizon exceeds one. -/
def critical (T : ℝ) := rate T / decline T

theorem critical_formula (hl : 1 < T) : critical T = 2*clock T/(3*T^2-1) := by
  have hT := zero_lt_one.trans hl
  have j : 0 < 3*T^2-1 := by nlinarith only [hl]
  have e : 0 < 1+T^2 := by positivity
  unfold critical rate decline clock
  field_simp
  ring

theorem critical_range (hl : 1 < T) : critical T ∈ Ioo 0 (clock T) := by
  have hT := zero_lt_one.trans hl
  exact ⟨div_pos (rate_pos hT) (decline_pos hl),
    (div_lt_iff₀ (decline_pos hl)).mpr (by
      rw [mul_comm]
      exact not_le.mp (mt (full_iff hT).mp (not_le.mpr hl)))⟩

/-- Critical noise for a terminal maximizer on the interval 1 < T ≤ turn. -/
def threshold (B T : ℝ) := signal B (critical T)/2

theorem threshold_pos (h : 1 ≤ B) (hl : 1 < T) : 0 < threshold B T := by
  have x := critical_range hl
  have p := increasing h ⟨le_rfl,by norm_num⟩ ⟨x.1.le,x.2.le.trans (clock_box T).2⟩ x.1
  rw [signal_zero h] at p
  exact half_pos p

theorem threshold_necessary (h : 1 ≤ B) (hl : 1 < T) (he : 0 ≤ η)
    (hm : ∀ t ∈ Icc 0 T, cost B T η t ≤ cost B T η T) : η ≤ threshold B T := by
  have q := necessary h (zero_lt_one.trans hl) he hm
  have j := critical_range hl
  rw [mul_comm,← le_div_iff₀ (decline_pos hl)] at q
  have a := (endpoint_le h (clock_box T) he ⟨j.1.le,j.2⟩).mp q
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by rwa [mul_comm])

theorem threshold_iff (h : 1 ≤ B) (hl : 1 < T) (hu : T ≤ turn) (he : 0 ≤ η) :
    (∀ t ∈ Icc 0 T, cost B T η t ≤ cost B T η T) ↔ η ≤ threshold B T := by
  refine ⟨threshold_necessary h hl he,fun e => ?_⟩
  have j := critical_range hl
  apply (peak_iff h (zero_lt_one.trans hl) hu he).mpr
  rw [mul_comm,← le_div_iff₀ (decline_pos hl)]
  exact (endpoint_le h (clock_box T) he ⟨j.1.le,j.2⟩).mpr (by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp e)

end Threshold

end Kasumi.Onset.Power
end

#print axioms Kasumi.Onset.Power.square
#print axioms Kasumi.Onset.Power.high_reading
#print axioms Kasumi.Onset.Power.high_spec
#print axioms Kasumi.Onset.Power.gap_range
#print axioms Kasumi.Onset.Power.gap_le_iff
#print axioms Kasumi.Onset.Power.increasing
#print axioms Kasumi.Onset.Power.signal_derivative
#print axioms Kasumi.Onset.Power.numerator_gain
#print axioms Kasumi.Onset.Power.denominator_gain
#print axioms Kasumi.Onset.Power.tangent_gain
#print axioms Kasumi.Onset.Power.tangent_increasing
#print axioms Kasumi.Onset.Power.convex_signal
#print axioms Kasumi.Onset.Power.signal_zero
#print axioms Kasumi.Onset.Power.shift_gain
#print axioms Kasumi.Onset.Power.move_left
#print axioms Kasumi.Onset.Power.rescale
#print axioms Kasumi.Onset.Power.clip
#print axioms Kasumi.Onset.Power.sharp
#print axioms Kasumi.Onset.Power.attained
#print axioms Kasumi.Onset.Power.diameter
#print axioms Kasumi.Onset.Power.ceiling
#print axioms Kasumi.Onset.Power.zero_error
#print axioms Kasumi.Onset.Power.gap_anti
#print axioms Kasumi.Onset.Power.square_open
#print axioms Kasumi.Onset.Power.increment_bound
#print axioms Kasumi.Onset.Power.split_energy
#print axioms Kasumi.Onset.Power.scaled_bound
#print axioms Kasumi.Onset.Power.high_limit
#print axioms Kasumi.Onset.Power.energy_rate
#print axioms Kasumi.Onset.Power.positive_rate
#print axioms Kasumi.Onset.Power.transition
#print axioms Kasumi.Onset.Power.zero_rate
#print axioms Kasumi.Onset.Power.ratio
#print axioms Kasumi.Onset.Power.compare_increments
#print axioms Kasumi.Onset.Power.increment_pair
#print axioms Kasumi.Onset.Power.reciprocal
#print axioms Kasumi.Onset.Power.gap_tight
#print axioms Kasumi.Onset.Power.weighted_tight
#print axioms Kasumi.Onset.Power.clock_range
#print axioms Kasumi.Onset.Power.clock_pos
#print axioms Kasumi.Onset.Power.rate_pos
#print axioms Kasumi.Onset.Power.weight_pos
#print axioms Kasumi.Onset.Power.clock_step
#print axioms Kasumi.Onset.Power.clock_strict
#print axioms Kasumi.Onset.Power.clock_lag
#print axioms Kasumi.Onset.Power.clock_derivative
#print axioms Kasumi.Onset.Power.rate_derivative
#print axioms Kasumi.Onset.Power.rate_drop
#print axioms Kasumi.Onset.Power.weighted_clock
#print axioms Kasumi.Onset.Power.turn_pos
#print axioms Kasumi.Onset.Power.turn_square
#print axioms Kasumi.Onset.Power.universal_value
#print axioms Kasumi.Onset.Power.universal_pos
#print axioms Kasumi.Onset.Power.factor
#print axioms Kasumi.Onset.Power.corr_deriv
#print axioms Kasumi.Onset.Power.rate_clock
#print axioms Kasumi.Onset.Power.uniform_clock
#print axioms Kasumi.Onset.Power.best_uniform
#print axioms Kasumi.Onset.Power.clock_box
#print axioms Kasumi.Onset.Power.peak
#print axioms Kasumi.Onset.Power.peak_eventually
#print axioms Kasumi.Onset.Power.peak_rate
#print axioms Kasumi.Onset.Power.high_mono
#print axioms Kasumi.Onset.Power.gap_floor
#print axioms Kasumi.Onset.Power.boundary_price
#print axioms Kasumi.Onset.Power.decline_clock
#print axioms Kasumi.Onset.Power.endpoint
#print axioms Kasumi.Onset.Power.necessary
#print axioms Kasumi.Onset.Power.peak_iff
#print axioms Kasumi.Onset.Power.unit_le_turn
#print axioms Kasumi.Onset.Power.full_iff
#print axioms Kasumi.Onset.Power.early
#print axioms Kasumi.Onset.Power.all_noise
#print axioms Kasumi.Onset.Power.unit_peak
#print axioms Kasumi.Onset.Power.endpoint_le
#print axioms Kasumi.Onset.Power.decline_pos
#print axioms Kasumi.Onset.Power.critical_formula
#print axioms Kasumi.Onset.Power.critical_range
#print axioms Kasumi.Onset.Power.threshold_pos
#print axioms Kasumi.Onset.Power.threshold_necessary
#print axioms Kasumi.Onset.Power.threshold_iff
