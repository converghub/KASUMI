import onset_readout

/-! Optimal estimation with bounded error in entropy density.
For a scalar increment in an admissible interval the extremal pair
ends at its upper endpoint. The same scalar problem determines the
minimax radius on the whole shearing tube for rules using one local
measurement. Sharpness survives exceptional cell assignments on null
sets. The result on sitewise rules does not constrain estimators that
jointly process observations at different sites. -/

noncomputable section
namespace Kasumi.Onset.Entropy
open General Coupled MeasureTheory Filter
open General.Axial Finset
open scoped Topology

section Gap

open Set

variable {B C u v R y η : ℝ}

theorem product_mono (h : 0 < B) (a : B ≤ C) (hu : u ∈ Icc (0:ℝ) (1/2)) :
    product B u ≤ product C u :=
  mul_le_mul (add_le_add a le_rfl) (add_le_add a le_rfl)
    (by linarith only [h,hu.2]) (by linarith only [a,h,hu.1])

theorem gap_min (h : 0 < B) (a : B ≤ C) (hr : R ≤ 1/2) (hu : 0 ≤ u)
    (hv : v ≤ R) (e : u ≤ v) :
    rise C R - rise C (R-(v-u)) ≤ rise B v - rise B u := by
  let t := R-(v-u)
  have p : 0 < C := h.trans_le a
  have r : R ∈ Icc (0:ℝ) (1/2) := ⟨hu.trans (e.trans hv),hr⟩
  have x : u ∈ Icc (0:ℝ) (1/2) := ⟨hu,e.trans (hv.trans hr)⟩
  have y : v ∈ Icc (0:ℝ) (1/2) := ⟨hu.trans e,hv.trans hr⟩
  have w : u ≤ t := by unfold t;linarith only [hv]
  have z : t ∈ Icc (0:ℝ) (1/2) := ⟨hu.trans w,by unfold t;linarith only [e,hr]⟩
  have s := (product_mono h a x).trans ((product_strict C).monotoneOn x z w)
  have j := sub_nonneg.mpr ((product_strict B).monotoneOn x y e)
  have k : product C R-product C t ≤ product B v-product B u := by
    rw [product_step,product_step]
    have d : R-t=v-u := by unfold t;ring
    rw [d]
    exact mul_le_mul_of_nonneg_left (by linarith only [w,hv]) (sub_nonneg.mpr e)
  have f : product C R / product C t ≤ product B v / product B u := by
    have d := div_le_div₀ j k (product_pos h x) s
    rw [sub_div,sub_div,div_self (product_pos p z).ne',div_self (product_pos h x).ne'] at d
    exact (sub_le_sub_iff_right _).mp d
  rw [rise_diff p z r,rise_diff h x y]
  exact Real.log_le_log (div_pos (product_pos p r) (product_pos p z)) f

def left (B R η : ℝ) := raw B (max 0 (rise B R - 2*η))

def radius (B R η : ℝ) := (R - left B R η) / 2

theorem left_spec (h : 0 < B) (hr : R ∈ Icc (0:ℝ) (1/2)) (he : 0 ≤ η) :
    left B R η ∈ Icc 0 R ∧ rise B (left B R η) = max 0 (rise B R - 2*η) := by
  have z : 0 ≤ rise B R := (rise_zero h).symm.le.trans
    ((rise_strict h).monotoneOn ⟨le_rfl,by norm_num⟩ hr hr.1)
  exact from_data h hr ⟨le_max_left _ _,max_le z (by linarith only [he])⟩

theorem width_bound (h : 0 < B) (a : B ≤ C) (hr : R ∈ Icc (0:ℝ) (1/2))
    (hu : 0 ≤ u) (hv : v ≤ R) (e : u ≤ v) (he : 0 ≤ η)
    (gap : rise B v - rise B u ≤ 2*η) :
    v-u ≤ 2*radius C R η := by
  have p := h.trans_le a
  obtain ⟨s,t⟩ := left_spec p hr he
  have k := (gap_min h a hr.2 hu hv e).trans gap
  have z : R-(v-u) ∈ Icc (0:ℝ) (1/2) := by
    constructor <;> linarith only [hu,hv,hr.2,e]
  have r : 0 ≤ rise C (R-(v-u)) := (rise_zero p).symm.le.trans
    ((rise_strict p).monotoneOn ⟨le_rfl,by norm_num⟩ z z.1)
  have l : left C R η ≤ R-(v-u) := by
    rw [← (rise_strict p).le_iff_le (Icc_subset_Icc_right hr.2 s) z,t]
    exact max_le r (by linarith only [k])
  unfold radius
  linarith only [l]

end Gap

section Scaling

open Set

theorem scaled_step (B k u v : ℝ) :
    product B v * product B (k*u) - product B u * product B (k*v) =
      (1-k)*(v-u) * (product B 0 * (1-(1+k)*(u+v)) - k*u*v) := by
  unfold product
  ring

theorem scaled {B k : ℝ} (h : 1 ≤ B) (hk : k ∈ Icc (0:ℝ) 1) :
    MonotoneOn (fun z => rise B z - rise B (k*z)) (Icc (0:ℝ) (1/16)) := by
  intro u hu v hv e
  have t := one_pos.trans_le h
  have s := Icc_subset_Icc_right (a := (0:ℝ)) (show (1:ℝ)/16 ≤ 1/2 by norm_num)
  have z (r : ℝ) (hr : r ∈ Icc (0:ℝ) (1/16)) : k*r ∈ Icc (0:ℝ) (1/2) :=
    ⟨mul_nonneg hk.1 hr.1,(mul_le_of_le_one_left hr.1 hk.2).trans (s hr).2⟩
  have a : 2 ≤ product B 0 := by
    rw [product_zero]
    nlinarith only [h,sq_nonneg (B-1)]
  have b : (1+k)*(u+v) ≤ 2*(1/8) :=
    mul_le_mul (by linarith only [hk.2]) (by linarith only [hu.2,hv.2])
      (add_nonneg hu.1 hv.1) (by norm_num)
  have c : k*u*v ≤ (1/16)*(1/16) := mul_le_mul
    ((mul_le_of_le_one_left hu.1 hk.2).trans hu.2) hv.2 hv.1 (by norm_num)
  have d := mul_le_mul_of_nonneg_right a (show 0 ≤ 1-(1+k)*(u+v) by linarith only [b])
  have r : 0 ≤ product B 0 * (1-(1+k)*(u+v)) - k*u*v := by linarith only [b,c,d]
  dsimp only
  rw [rise_diff t (z u hu) (s hu),rise_diff t (z v hv) (s hv)]
  apply Real.log_le_log (div_pos (product_pos t (s hu)) (product_pos t (z u hu)))
  rw [div_le_div_iff₀ (product_pos t (z u hu)) (product_pos t (z v hv)),← sub_nonneg,
    scaled_step]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hk.2) (sub_nonneg.mpr e)) r

end Scaling

section Estimation

open Set

variable {B C R S y η t u v r : ℝ}

/-- Midpoint of the inverse images of the surviving interval ends.
An impossible datum returns zero. Feasibility can be tested separately. -/
def estimate (B R η y : ℝ) :=
  let m := floorReading (y-η)
  let n := ceilReading B R (y+η)
  if m ≤ n then (raw B m + raw B n)/2 else 0

theorem estimate_range (h : 0 < B) (hr : R ∈ Icc (0:ℝ) (1/2)) (η y : ℝ) :
    estimate B R η y ∈ Icc 0 R := by
  dsimp only [estimate]
  split
  next ok =>
    have s := strip h hr _ _ ok
    have a := ((s.2 _).mpr ⟨le_rfl,s.1⟩).1
    have b := ((s.2 _).mpr ⟨s.1,le_rfl⟩).1
    constructor <;> linarith only [a.1,b.1,a.2,b.2]
  exact ⟨le_rfl,hr.1⟩

theorem estimate_bounds (h : 0 < B) (hr : R ∈ Icc (0:ℝ) (1/2))
    (ht : t ∈ Icc (0:ℝ) R) (hy : |rise B t-y| ≤ η) :
    let m := raw B (floorReading (y-η))
    let n := raw B (ceilReading B R (y+η))
    m ∈ Icc 0 R ∧ n ∈ Icc 0 R ∧ t ∈ Icc m n ∧ rise B n - rise B m ≤ 2*η ∧
      estimate B R η y = (m+n)/2 ∧ |estimate B R η y-t| ≤ (n-m)/2 := by
  have e := Set.mem_image_of_mem (rise B) ht
  rw [range h hr] at e
  have l := abs_le.mp hy
  have z : rise B t ∈ Icc (y-η) (y+η) := by constructor <;> linarith only [l.1,l.2]
  have ok : floorReading (y-η) ≤ ceilReading B R (y+η) :=
    (max_le z.1 e.1).trans (le_min z.2 e.2)
  obtain ⟨p,k⟩ := strip h hr _ _ ok
  have a := (k _).mpr ⟨le_rfl,p⟩
  have b := (k _).mpr ⟨p,le_rfl⟩
  have j := (k _).mp ⟨ht,z⟩
  refine ⟨a.1,b.1,j,by linarith only [a.2.1,b.2.2],if_pos ok,?_⟩
  simp only [estimate,if_pos ok,abs_le]
  constructor <;> linarith only [j.1,j.2]

theorem estimate_global (h : 0 < B) (a : B ≤ C) (hr : R ∈ Icc (0:ℝ) (1/2))
    (hs : S ∈ Icc (0:ℝ) R) (he : 0 ≤ η)
    (ht : t ∈ Icc (0:ℝ) S) (hy : |rise B t-y| ≤ η) :
    |estimate B S η y-t| ≤ radius C R η := by
  obtain ⟨m,n,k,g,_,b⟩ := estimate_bounds h ⟨hs.1,hs.2.trans hr.2⟩ ht hy
  have p := width_bound h a hr m.1 (n.2.trans hs.2) (k.1.trans k.2) he g
  exact b.trans (by linarith only [p])

theorem estimate_spec (h : 0 < B) (hr : R ∈ Icc (0:ℝ) (1/2)) (he : 0 ≤ η)
    (ht : t ∈ Icc (0:ℝ) R) (hy : |rise B t-y| ≤ η) :
    |estimate B R η y-t| ≤ radius B R η :=
  estimate_global h le_rfl hr ⟨hr.1,le_rfl⟩ he ht hy

theorem left_gap (h : 0 < B) (hr : R ∈ Icc (0:ℝ) (1/2)) (he : 0 ≤ η) :
    rise B R - rise B (left B R η) ≤ 2*η := by
  rw [(left_spec h hr he).2]
  linarith only [le_max_right (0:ℝ) (rise B R-2*η)]

theorem worst (h : 0 < B) (hr : R ∈ Icc (0:ℝ) (1/2)) (he : 0 ≤ η) :
    let y := rise B R - η
    let u := left B R η
    u ∈ Icc 0 R ∧ |rise B u-y| ≤ η ∧ |rise B R-y| ≤ η ∧
    estimate B R η y = (u+R)/2 ∧ R-u = 2*radius B R η := by
  obtain ⟨t,p⟩ := left_spec h hr he
  have v := (rise_strict h).monotoneOn (Icc_subset_Icc_right hr.2 t) hr t.2
  refine ⟨t,?_,?_,?_,by unfold radius;ring⟩
  · have k := left_gap h hr he
    rw [abs_le]
    constructor <;> linarith only [v,k]
  · rw [abs_le]
    constructor <;> linarith only [he]
  have z : floorReading (rise B R-η-η) = rise B (left B R η) := by
    rw [floorReading,p,max_comm,show rise B R-η-η = rise B R-2*η by ring]
  have e : ceilReading B R (rise B R-η+η) = rise B R := by simp [ceilReading]
  dsimp only [estimate]
  rw [z,e,if_pos v,raw_rise h (Icc_subset_Icc_right hr.2 t),raw_rise h hr]

end Estimation

section Noisy

open Set

variable {B R η r u v y : ℝ}

def Covers (B R η r : ℝ) (A : ℝ → ℝ) :=
  ∀ t ∈ Icc (0:ℝ) R, ∀ y, |rise B t-y| ≤ η → |A y-t| ≤ r

/-- No estimator can separate the two endpoints surviving the
observation at the top of the response curve. -/
theorem optimal (h : 0 < B) (hr : R ∈ Icc (0:ℝ) (1/2)) (he : 0 ≤ η) (r : ℝ) :
    (∃ A, Covers B R η r A) ↔ radius B R η ≤ r := by
  constructor
  · rintro ⟨A,k⟩
    obtain ⟨t,a,b,_,d⟩ := worst h hr he
    have f := abs_le.mp (k _ t _ a)
    have g := abs_le.mp (k R ⟨hr.1,le_rfl⟩ _ b)
    linarith only [f.2,g.1,d]
  exact fun p => ⟨estimate B R η,fun _ ht _ hy => (estimate_spec h hr he ht hy).trans p⟩

theorem radius_bounds (h : 0 < B) (hr : R ∈ Icc (0:ℝ) (1/2)) (he : 0 ≤ η) :
    0 ≤ radius B R η ∧ radius B R η ≤ R/2 := by
  have s := (left_spec h hr he).1
  unfold radius
  constructor <;> linarith only [s.1,s.2]

theorem diameter (h : 0 < B) (hr : R ∈ Icc (0:ℝ) (1/2)) (he : 0 ≤ η) :
    IsGreatest {d | ∃ u ∈ Icc (0:ℝ) R, ∃ v ∈ Icc (0:ℝ) R, ∃ y : ℝ,
      |rise B u-y| ≤ η ∧ |rise B v-y| ≤ η ∧ d = |v-u|} (2*radius B R η) := by
  obtain ⟨t,a,b,_,d⟩ := worst h hr he
  refine ⟨⟨_,t,R,⟨hr.1,le_rfl⟩,_,a,b,by rw [abs_of_nonneg (sub_nonneg.mpr t.2),d]⟩,?_⟩
  rintro _ ⟨u,hu,v,hv,y,f,g,rfl⟩
  have c := abs_le.mp (estimate_spec h hr he hu f)
  have j := abs_le.mp (estimate_spec h hr he hv g)
  rw [abs_le]
  constructor <;> linarith only [c.1,c.2,j.1,j.2]

theorem saturation (h : 0 < B) (hr : R ∈ Icc (0:ℝ) (1/2)) (he : 0 ≤ η) :
    radius B R η = R/2 ↔ rise B R ≤ 2*η := by
  obtain ⟨p,k⟩ := left_spec h hr he
  have z : (0:ℝ) ∈ Icc (0:ℝ) (1/2) := ⟨le_rfl,by norm_num⟩
  have e : radius B R η = R/2 ↔ left B R η = 0 := by
    unfold radius
    constructor <;> intro t <;> linarith only [t]
  rw [e,← (rise_strict h).injOn.eq_iff (Icc_subset_Icc_right hr.2 p) z,
    k,rise_zero h,max_eq_left_iff,sub_nonpos]

theorem noiseless (h : 0 < B) (hr : R ∈ Icc (0:ℝ) (1/2)) :
    radius B R 0 = 0 := by
  have z := (rise_zero h).symm.le.trans
    ((rise_strict h).monotoneOn ⟨le_rfl,by norm_num⟩ hr hr.1)
  rw [radius,left,mul_zero,sub_zero,max_eq_right z,raw_rise h hr,sub_self,zero_div]

theorem radius_scale (h : 0 < B) (hr : R ∈ Ico (0:ℝ) (1/2)) (he : 0 ≤ η) :
    radius B R η ≤ η / slope B R := by
  have r : R ∈ Icc (0:ℝ) (1/2) := ⟨hr.1,hr.2.le⟩
  have t := (left_spec h r he).1
  have u := (secant h (Icc_subset_Icc_right r.2 t) r).1.trans (left_gap h r he)
  rw [le_div_iff₀ (slope_pos h hr),radius]
  linarith only [u]

end Noisy

section Limit

open Set

variable {B R η : ℝ}

theorem left_limit (h : 0 < B) (hr : R ∈ Ico (0:ℝ) (1/2)) :
    Tendsto (left B R) (𝓝[>] (0:ℝ)) (𝓝 R) := by
  have z : Tendsto (fun η : ℝ => R-2*(η/slope B R)) (𝓝[>] 0) (𝓝 R) := by
    have t : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds (x := R) |>.sub
      ((t.div_const (slope B R)).const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' z tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have e := radius_scale h hr (show 0 < η from hη).le
    unfold radius at e
    linarith only [e]
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (left_spec h ⟨hr.1,hr.2.le⟩ (show 0 < η from hη).le).1.2

theorem radius_sandwich (h : 0 < B) (hr : R ∈ Ico (0:ℝ) (1/2))
    (he : 0 < η) (hs : 2*η ≤ rise B R) :
    (slope B (left B R η))⁻¹ ≤ radius B R η / η ∧
    radius B R η / η ≤ (slope B R)⁻¹ := by
  have r : R ∈ Icc (0:ℝ) (1/2) := ⟨hr.1,hr.2.le⟩
  obtain ⟨t,w⟩ := left_spec h r he.le
  have z := (secant h (Icc_subset_Icc_right hr.2.le t) r).2
  rw [w,max_eq_right (sub_nonneg.mpr hs)] at z
  have p := slope_pos h (u := left B R η) ⟨t.1,t.2.trans_lt hr.2⟩
  constructor
  · rw [← one_div,div_le_div_iff₀ p he,radius]
    linarith only [z]
  rw [← one_div,div_le_div_iff₀ he (slope_pos h hr),one_mul]
  exact (le_div_iff₀ (slope_pos h hr)).mp (radius_scale h hr he.le)

/-- The reciprocal terminal slope is both a global error multiplier
and the exact small-noise gain. -/
theorem radius_limit (h : 0 < B) (hr : R ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (fun η => radius B R η / η) (𝓝[>] (0:ℝ)) (𝓝 ((slope B R)⁻¹)) := by
  have t : R ∈ Ico (0:ℝ) (1/2) := ⟨hr.1.le,hr.2⟩
  have a := ((slope_cont h ⟨hr.1.le,hr.2.le⟩).tendsto.comp (left_limit h t)).inv₀
    (slope_pos h t).ne'
  have b : 0 < rise B R / 2 := half_pos ((rise_zero h).symm.trans_lt
    (rise_strict h ⟨le_rfl,by norm_num⟩ ⟨hr.1.le,hr.2.le⟩ hr.1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT b] with η hη
    exact (radius_sandwich h t hη.1 (by linarith only [hη.2])).1
  filter_upwards [Ioo_mem_nhdsGT b] with η hη
  exact (radius_sandwich h t hη.1 (by linarith only [hη.2])).2

end Limit

section Sensors

open Set

/-- A sitewise estimator is allowed to know the cell, the spacetime
point and the entropy increment measured at that point. The estimate
must work for every reported value in the error band at almost every
occupied site for each underlying solution. -/
def SiteRecovery (q : Shock.Strength) (M Y Z b a η r : ℝ) (A : Bool → X → ℝ → ℝ) :=
  let g := background q M Y Z b a
  ∀ w, Ignition.Fitted g liquid solid b M q.Q 0 w →
    ∀ᵐ x ∂volume.restrict (Trigger.tube b M q.Q), ∀ c, x ∈ g.geo.cell c →
      ∀ y, |read q M Y Z b a 0 w c x-y| ≤ η → |A c x y - w x| ≤ r

def siteEstimate (b M Q η : ℝ) (_ : Bool) (x : X) :=
  estimate (Ignition.base b x) (limit b M Q x) η

variable {q : Shock.Strength} {M Y Z b a η r : ℝ} {A : Bool → X → ℝ → ℝ}

theorem site_upper (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (he : 0 ≤ η)
    (e : radius (1+b^2) (1/64) η ≤ r) :
    SiteRecovery q M Y Z b a η r (siteEstimate b M q.Q η) := by
  intro w hw
  have v := (Ignition.fitted_iff (pair q M Y Z b a)
    (solution q M Y Z hb ha) (zones q M Y Z b a)).mp hw
  filter_upwards [ae_restrict_mem (Trigger.tube_closed b M q.Q).measurableSet] with x hx c _ y hy
  rw [(any_law q M Y Z c b a v le_rfl (by norm_num) hx.1.1).1] at hy
  have p : 0 < Ignition.base b x := Ignition.base_pos hx.1.1
  have h : Ignition.base b x ≤ 1+b^2 := add_le_add le_rfl
    (mul_le_of_le_one_right (sq_nonneg _) hx.1.2)
  have u : limit b M q.Q x ≤ 1/64 := by
    have h := pow_le_pow_left₀ (Trigger.amp_bounds b M q.Q x).1
      (Trigger.amp_tube b M q.Q hx) 2
    exact h.trans (by norm_num)
  have z := (Ignition.attainable b M q.Q x hx.1.1).mp ⟨w,v,rfl⟩
  exact (estimate_global p h (by constructor <;> norm_num : (1:ℝ)/64 ∈ Set.Icc 0 (1/2))
    ⟨(limit_bound b M q.Q x).1,u⟩ he z hy).trans e

theorem site_nonnegative (hb : 0 ≤ b) (ha : 0 ≤ a) (he : 0 ≤ η)
    (f : SiteRecovery q M Y Z b a η r A) : 0 ≤ r := by
  have j := solution q M Y Z hb ha
  have cover := j.cover
  rw [zones,Measure.restrict_univ] at cover
  have t : ∀ᵐ _ ∂volume.restrict (Trigger.tube b M q.Q), (0:ℝ) ≤ r := by
    filter_upwards [ae_restrict_of_ae (s := Trigger.tube b M q.Q) cover,
      f 0 (Ignition.fit (pair q M Y Z b a) j (Ignition.stopped b M q.Q))] with x hx hy
    obtain ⟨c,hc⟩ := hx.exists
    exact (abs_nonneg _).trans
      (hy c hc _ (by rw [sub_self,abs_zero];exact he))
  exact (Trigger.tube_ae b M q.Q (f := fun _ => 0) continuous_const r).mp t _
    (Trigger.terminal_mem b M q.Q)

theorem rise_continuous (w : Scalar)
    (h : Ignition.History b M q.Q 0 w) :
    ContinuousOn (fun x => rise (Ignition.base b x) (w x)) (Trigger.tube b M q.Q) := by
  have v : Continuous (Ignition.base b) :=
    continuous_const.add (continuous_const.mul (continuous_apply 0))
  have t : Continuous (fun x => product (Ignition.base b x) (w x)) :=
    (v.add h.smooth.continuous).mul (v.add (continuous_const.sub h.smooth.continuous))
  have k : Continuous (fun x => product (Ignition.base b x) 0) :=
    (v.add continuous_const).mul (v.add continuous_const)
  have p (x : X) (hx : x ∈ Trigger.tube b M q.Q) :
      0 < product (Ignition.base b x) 0 := product_pos (Ignition.base_pos hx.1.1)
        ⟨le_rfl,by norm_num⟩
  apply (t.continuousOn.div k.continuousOn (fun x hx => (p x hx).ne')).log
  intro x hx
  have u := (Ignition.attainable b M q.Q x hx.1.1).mp ⟨w,h,rfl⟩
  exact (div_pos (product_pos (Ignition.base_pos hx.1.1)
    (Icc_subset_Icc_right (limit_bound b M q.Q x).2 u)) (p x hx)).ne'

end Sensors

section Lower

open Set

variable {q : Shock.Strength} {M Y Z b a η r : ℝ} {A : Bool → X → ℝ → ℝ}

/-- A strict overlap of two measurement intervals forces a lower
bound even at a point where the cell assignment might be exceptional. -/
theorem overlap (hb : 0 ≤ b) (ha : 0 ≤ a) (f : SiteRecovery q M Y Z b a η r A)
    {u v : Scalar} (hu : Ignition.History b M q.Q 0 u) (hv : Ignition.History b M q.Q 0 v)
    {x : X} (hx : x ∈ Trigger.tube b M q.Q)
    (e : |rise (Ignition.base b x) (u x) - rise (Ignition.base b x) (v x)| < 2*η) :
    |v x-u x| ≤ 2*r := by
  let s := Trigger.tube b M q.Q
  let p := fun w : Scalar => fun z => rise (Ignition.base b z) (w z)
  let D := fun z => min (|v z-u z| - 2*r) (2*η - |p u z - p v z|)
  have t := pair q M Y Z b a
  have j := solution q M Y Z hb ha
  have h := j.cover
  rw [zones,Measure.restrict_univ] at h
  have a₁ : ContinuousOn D s := by
    have c := (hv.smooth.continuous.sub hu.smooth.continuous).abs.continuousOn (s := s)
    have a : ContinuousOn (p u) s := rise_continuous u hu
    have k : ContinuousOn (p v) s := rise_continuous v hv
    exact (c.sub continuousOn_const).inf (continuousOn_const.sub (a.sub k).abs)
  have a₂ : ∀ᵐ z ∂volume.restrict s, D z ≤ 0 := by
    filter_upwards [f u (Ignition.fit t j hu), f v (Ignition.fit t j hv),
      ae_restrict_of_ae (s := s) h,
      ae_restrict_mem (Trigger.tube_closed b M q.Q).measurableSet] with z a₃ a₄ hc hz
    by_cases d : 2*η ≤ |p u z - p v z|
    · exact min_le_of_right_le (sub_nonpos.mpr d)
    obtain ⟨c,k⟩ := hc.exists
    let y := (p u z + p v z)/2
    have g := abs_le.mp (not_le.mp d).le
    have s₁ := a₃ c k y (by
      rw [(any_law q M Y Z c b a hu le_rfl (by norm_num) hz.1.1).1]
      change |p u z-y| ≤ η
      unfold y
      rw [abs_le]
      constructor <;> linarith only [g.1,g.2])
    have s₂ := a₄ c k y (by
      rw [(any_law q M Y Z c b a hv le_rfl (by norm_num) hz.1.1).1]
      change |p v z-y| ≤ η
      unfold y
      rw [abs_le]
      constructor <;> linarith only [g.1,g.2])
    apply min_le_of_left_le
    rw [sub_nonpos,abs_le]
    obtain ⟨l₁,l₂⟩ := abs_le.mp s₁
    obtain ⟨r₁,r₂⟩ := abs_le.mp s₂
    constructor <;> linarith only [l₁,l₂,r₁,r₂]
  have y := tube_ae_le a₁ (continuousOn_const (c := (0:ℝ))) a₂ x hx
  exact sub_nonpos.mp ((min_le_iff.mp y).resolve_right (not_le.mpr (sub_pos.mpr e)))

end Lower

section TubePrice

open Set

variable {q : Shock.Strength} {M Y Z b a η r : ℝ} {A : Bool → X → ℝ → ℝ}

theorem site_lower (hb : 0 ≤ b) (ha : 0 ≤ a) (he : 0 ≤ η)
    (f : SiteRecovery q M Y Z b a η r A) : radius (1+b^2) (1/64) η ≤ r := by
  let B := 1+b^2
  let R : ℝ := 1/64
  let x := Trigger.terminal M q.Q
  have t : 0 < B := by unfold B;positivity
  have s : R ∈ Icc (0:ℝ) (1/2) := by unfold R;constructor <;> norm_num
  have d := site_nonnegative hb ha he f
  have p := (left_spec t s he).1
  have j := left_gap t s he
  by_contra! k
  change r < (R - left B R η)/2 at k
  obtain ⟨z,z₁,z₂⟩ := exists_between (show left B R η < R - 2*r by
    rw [lt_sub_comm,mul_comm]
    exact (lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp k)
  have a₁ : 0 ≤ z := p.1.trans z₁.le
  have a₂ : z < R := by linarith only [z₂,d]
  have az : z ∈ Icc (0:ℝ) (1/2) := ⟨a₁,a₂.le.trans s.2⟩
  have l := rise_strict t (Icc_subset_Icc_right s.2 p) az z₁
  have hz := rise_strict t az s a₂
  have gap : |rise B R-rise B z| < 2*η := by
    rw [abs_of_pos (sub_pos.mpr hz)]
    linarith only [j,l]
  have e : (Trigger.amp b M q.Q x)^2 = R := by
    rw [Trigger.amp_center b M q.Q (x := x) rfl rfl rfl rfl]
    norm_num [R]
  have hx := Trigger.terminal_mem b M q.Q
  have att := fun m (h : m ∈ Set.Icc 0 R) => (Ignition.attainable b M q.Q x hx.1.1).mpr
    (show m ∈ Set.Icc 0 ((Trigger.amp b M q.Q x)^2) by rwa [e])
  obtain ⟨u,hu,eu⟩ := att R ⟨s.1,le_rfl⟩
  obtain ⟨v,hv,ev⟩ := att z ⟨a₁,a₂.le⟩
  have i := overlap hb ha f hu hv (x := x) hx (by
    rw [eu,ev,Ignition.base,show x 0 = 1 from rfl,mul_one]
    exact gap)
  rw [eu,ev] at i
  linarith only [z₂,(abs_le.mp i).1]

theorem site_minimax (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (he : 0 ≤ η) (r : ℝ) :
    (∃ A, SiteRecovery q M Y Z b a η r A) ↔ radius (1+b^2) (1/64) η ≤ r :=
  ⟨fun ⟨_,f⟩ => site_lower hb ha he f,
    fun t => ⟨_,site_upper q M Y Z hb ha he t⟩⟩

theorem site_limit (b : ℝ) :
    Tendsto (fun η => radius (1+b^2) (1/64) η / η) (𝓝[>] (0:ℝ))
      (𝓝 ((32/31)*(1+b^2+1/64)*(1+b^2+63/64))) := by
  rw [← inverse_gain]
  exact radius_limit (by positivity) (by constructor <;> norm_num)

end TubePrice


end Kasumi.Onset.Entropy

end

#print axioms Kasumi.Onset.Entropy.product_mono
#print axioms Kasumi.Onset.Entropy.gap_min
#print axioms Kasumi.Onset.Entropy.left_spec
#print axioms Kasumi.Onset.Entropy.width_bound
#print axioms Kasumi.Onset.Entropy.scaled_step
#print axioms Kasumi.Onset.Entropy.scaled
#print axioms Kasumi.Onset.Entropy.estimate_range
#print axioms Kasumi.Onset.Entropy.estimate_bounds
#print axioms Kasumi.Onset.Entropy.estimate_global
#print axioms Kasumi.Onset.Entropy.estimate_spec
#print axioms Kasumi.Onset.Entropy.left_gap
#print axioms Kasumi.Onset.Entropy.worst
#print axioms Kasumi.Onset.Entropy.optimal
#print axioms Kasumi.Onset.Entropy.radius_bounds
#print axioms Kasumi.Onset.Entropy.diameter
#print axioms Kasumi.Onset.Entropy.saturation
#print axioms Kasumi.Onset.Entropy.noiseless
#print axioms Kasumi.Onset.Entropy.radius_scale
#print axioms Kasumi.Onset.Entropy.left_limit
#print axioms Kasumi.Onset.Entropy.radius_sandwich
#print axioms Kasumi.Onset.Entropy.radius_limit
#print axioms Kasumi.Onset.Entropy.site_upper
#print axioms Kasumi.Onset.Entropy.site_nonnegative
#print axioms Kasumi.Onset.Entropy.rise_continuous
#print axioms Kasumi.Onset.Entropy.overlap
#print axioms Kasumi.Onset.Entropy.site_lower
#print axioms Kasumi.Onset.Entropy.site_minimax
#print axioms Kasumi.Onset.Entropy.site_limit
