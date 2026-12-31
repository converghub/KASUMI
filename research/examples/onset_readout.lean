import onset_entropy

/-! Pointwise recovery from entropy density in the eleven-species system.
A single scalar readout at a site determines the member energies. We
characterize noisy feasible intervals and the best gains, including
essential bounds that use only the physically occupied cells. -/

noncomputable section
namespace Kasumi.Onset.Entropy
open General Coupled MeasureTheory Filter
open General.Axial Finset
open scoped Topology

section Observation

def product (B u : ℝ) := (B + u) * (B + (1-u))

def rise (B u : ℝ) := Real.log (product B u / product B 0)

def read (q : Shock.Strength) (M Y Z b a δ : ℝ) (w : Scalar) (c : Bool) (x : X) :=
  total (flow q M Y Z b a δ w) c 0 x - total (flow q M Y Z b a 0 0) c 0 x

variable (q : Shock.Strength) (M Y Z b a δ : ℝ) (w : Scalar)

theorem slide_constant (i : Bool) (c : Bool) :
    component (flow q M Y Z b a δ w) (slider i) c = component (background q M Y Z b a) (slider i) c := by
  have t := Carrier.unchanged (background q M Y Z b a) w (Ignition.source b M q.Q δ w) c
    (show slider i ≠ liquid by simp [slider,liquid])
    (show slider i ≠ solid by simp [slider,solid])
  funext k x
  simp only [flow, Ignition.trial,component,specific,t.1,t.2.1]

theorem mixed_diff (c : Bool) (i : Hidden.I) (x : X) :
    let p := flow q M Y Z b a δ w
    let g := flow q M Y Z b a 0 0
    let B := Ignition.base b x
    component p (.inr i) c 0 x - component g (.inr i) c 0 x =
      (if i = (0,true) then Real.log (B+w x) - Real.log B else 0) +
      (if i = (3,true) then Real.log (B+(1-w x)) - Real.log (B+1) else 0) := by
  simp only [mixed_stream,Carrier.stream,Fin.cases_zero,one_mul]
  by_cases l : i = (0,true)
  · subst i
    simp +decide [mixedTemp,Carrier.increment,liquid,solid,Hidden.slope,Ignition.base]
  by_cases r : i = (3,true)
  · subst i
    simp +decide [mixedTemp,Carrier.increment,liquid,solid,Hidden.slope,Ignition.base]
  simp [mixedTemp,Carrier.increment,liquid,solid,l,r]

theorem read_eq (c : Bool) {x : X} (ht : 0 ≤ x 0) (hw : w x ∈ Set.Icc (0:ℝ) (1/2)) :
    read q M Y Z b a δ w c x = rise (Ignition.base b x) (w x) := by
  let B := Ignition.base b x
  have hp : 0 < B := Ignition.base_pos ht
  have hy : 0 < B+w x := add_pos_of_pos_of_nonneg hp hw.1
  have hk : 0 < B+(1-w x) := by linarith only [hp,hw.2]
  have hz : 0 < B+1 := add_pos hp one_pos
  rw [read,total,total,← sum_sub_distrib,group]
  simp only [gas_reduction,slide_constant,mixed_diff,sum_add_distrib,sub_self,zero_add]
  simp only [sum_ite_eq',mem_univ,if_true]
  change Real.log (B+w x) - Real.log B + (Real.log (B+(1-w x))-Real.log (B+1)) = rise B (w x)
  rw [rise,product,product,add_zero,sub_zero,Real.log_div (mul_pos hy hk).ne' (mul_pos hp hz).ne',
    Real.log_mul hy.ne' hk.ne',Real.log_mul hp.ne' hz.ne']
  ring

end Observation

section Scalar

variable {B u v r : ℝ}

theorem product_zero (B : ℝ) : product B 0 = B*(B+1) := by
  simp [product]

theorem product_step (B u v : ℝ) :
    product B v - product B u = (v-u)*(1-u-v) := by
  unfold product
  ring

theorem product_pos (h : 0 < B) (hu : u ∈ Set.Icc (0:ℝ) (1/2)) :
    0 < product B u :=
  mul_pos (add_pos_of_pos_of_nonneg h hu.1) (by linarith only [hu.2,h])

theorem product_strict (B : ℝ) : StrictMonoOn (product B) (Set.Icc (0:ℝ) (1/2)) := by
  intro u hu v hv huv
  rw [← sub_pos,product_step]
  exact mul_pos (sub_pos.mpr huv) (by linarith only [hv.2,huv])

theorem rise_strict (h : 0 < B) : StrictMonoOn (rise B) (Set.Icc (0:ℝ) (1/2)) := by
  intro u hu v hv huv
  have p := product_pos h (u := 0) ⟨le_rfl,by norm_num⟩
  exact Real.strictMonoOn_log (div_pos (product_pos h hu) p)
    (div_pos (product_pos h hv) p)
    ((div_lt_div_iff_of_pos_right p).mpr (product_strict B hu hv huv))

theorem rise_zero (h : 0 < B) : rise B 0 = 0 := by
  rw [rise,div_self (product_pos h (u := 0) ⟨le_rfl,by norm_num⟩).ne',Real.log_one]

theorem rise_diff (h : 0 < B)
    (hu : u ∈ Set.Icc (0:ℝ) (1/2)) (hv : v ∈ Set.Icc (0:ℝ) (1/2)) :
    rise B v - rise B u = Real.log (product B v / product B u) := by
  have z := (product_pos h (u := 0) ⟨le_rfl,by norm_num⟩).ne'
  have a := (product_pos h hu).ne'
  have b := (product_pos h hv).ne'
  simp only [rise,Real.log_div a z,Real.log_div b z,Real.log_div b a,sub_sub_sub_cancel_right]

def slope (B u : ℝ) := (1-2*u)/product B u

theorem secant (h : 0 < B) (hu : u ∈ Set.Icc (0:ℝ) (1/2))
    (hv : v ∈ Set.Icc (0:ℝ) (1/2)) :
    slope B v * (v-u) ≤ rise B v - rise B u ∧
    rise B v - rise B u ≤ slope B u * (v-u) := by
  have p := product_pos h hu
  have t := product_pos h hv
  have j := div_pos t p
  rw [rise_diff h hu hv]
  constructor
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos j)
    rw [inv_div,← div_self t.ne',← sub_div,slope,div_mul_eq_mul_div,product_step]
    exact (div_le_div_iff_of_pos_right t).mpr (by nlinarith only [sq_nonneg (v-u)])
  apply le_trans (Real.log_le_sub_one_of_pos j)
  rw [← div_self p.ne',← sub_div,slope,div_mul_eq_mul_div,product_step]
  exact (div_le_div_iff_of_pos_right p).mpr (by nlinarith only [sq_nonneg (v-u)])

theorem slope_pos (h : 0 < B) (hu : u ∈ Set.Ico (0:ℝ) (1/2)) : 0 < slope B u :=
  div_pos (by linarith only [hu.2]) (product_pos h ⟨hu.1,hu.2.le⟩)

theorem slope_anti (h : 0 < B) : AntitoneOn (slope B) (Set.Icc (0:ℝ) (1/2)) := by
  intro u hu v hv a
  exact div_le_div₀ (by linarith only [hu.2]) (by linarith only [a])
    (product_pos h hu) ((product_strict B).monotoneOn hu hv a)

end Scalar

section Optimal

open Set

variable {B u v R : ℝ}

theorem slope_cont (h : 0 < B) (hu : u ∈ Icc (0:ℝ) (1/2)) :
    ContinuousAt (slope B) u := by
  have a : Continuous (fun t : ℝ => 1-2*t) := by fun_prop
  have b : Continuous (product B) := by unfold product;fun_prop
  exact a.continuousAt.div b.continuousAt (product_pos h hu).ne'

theorem ordered_bounds (h : 0 < B) (hr : R ≤ 1/2) (hu : u ∈ Icc (0:ℝ) R)
    (hv : v ∈ Icc (0:ℝ) R) (a : u ≤ v) :
    slope B R * (v-u) ≤ rise B v - rise B u ∧
    rise B v - rise B u ≤ slope B 0 * (v-u) := by
  have s := Icc_subset_Icc_right (a := (0:ℝ)) hr
  have t := secant h (s hu) (s hv)
  have i := slope_anti h (s hv) ⟨hu.1.trans hu.2,hr⟩ hv.2
  have j := slope_anti h ⟨le_rfl,by norm_num⟩ (s hu) hu.1
  exact ⟨(mul_le_mul_of_nonneg_right i (sub_nonneg.mpr a)).trans t.1,
    t.2.trans (mul_le_mul_of_nonneg_right j (sub_nonneg.mpr a))⟩

theorem bounds (h : 0 < B) (hr : R ≤ 1/2) (hu : u ∈ Icc (0:ℝ) R) (hv : v ∈ Icc (0:ℝ) R) :
    slope B R * |v-u| ≤ |rise B v - rise B u| ∧
    |rise B v - rise B u| ≤ slope B 0 * |v-u| := by
  have s := Icc_subset_Icc_right (a := (0:ℝ)) hr
  rcases le_total u v with a|a
  · rw [abs_of_nonneg (sub_nonneg.mpr a),abs_of_nonneg
      (sub_nonneg.mpr ((rise_strict h).monotoneOn (s hu) (s hv) a))]
    exact ordered_bounds h hr hu hv a
  rw [abs_sub_comm,abs_sub_comm (rise B v),abs_of_nonneg (sub_nonneg.mpr a),abs_of_nonneg
    (sub_nonneg.mpr ((rise_strict h).monotoneOn (s hv) (s hu) a))]
  exact ordered_bounds h hr hv hu a

theorem best (h : 0 < B) (hr : R ∈ Ioc (0:ℝ) (1/2)) (m L : ℝ) :
    (∀ u ∈ Icc (0:ℝ) R, ∀ v ∈ Icc (0:ℝ) R,
      m * |v-u| ≤ |rise B v - rise B u| ∧
      |rise B v - rise B u| ≤ L * |v-u|) ↔ m ≤ slope B R ∧ slope B 0 ≤ L := by
  have s := Icc_subset_Icc_right (a := (0:ℝ)) hr.2
  have z : (0:ℝ) ∈ Icc 0 R := ⟨le_rfl,hr.1.le⟩
  have r : R ∈ Icc (0:ℝ) R := ⟨hr.1.le,le_rfl⟩
  constructor
  · intro k
    constructor
    · apply ge_of_tendsto ((slope_cont h (s r)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio R)))
      filter_upwards [Ioo_mem_nhdsLT hr.1] with u hu
      have a : u ∈ Icc (0:ℝ) R := ⟨hu.1.le,hu.2.le⟩
      have e := (k u a R r).1
      rw [abs_of_pos (sub_pos.mpr hu.2),abs_of_pos
        (sub_pos.mpr (rise_strict h (s a) (s r) hu.2))] at e
      exact le_of_mul_le_mul_right (e.trans (secant h (s a) (s r)).2) (sub_pos.mpr hu.2)
    apply le_of_tendsto ((slope_cont h (s z)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
    filter_upwards [Ioo_mem_nhdsGT hr.1] with u hu
    have a : u ∈ Icc (0:ℝ) R := ⟨hu.1.le,hu.2.le⟩
    have e := (k 0 z u a).2
    rw [abs_of_pos (sub_pos.mpr hu.1),abs_of_pos
      (sub_pos.mpr (rise_strict h (s z) (s a) hu.1))] at e
    exact le_of_mul_le_mul_right ((secant h (s z) (s a)).1.trans e) (sub_pos.mpr hu.1)
  rintro ⟨p,t⟩ u hu v hv
  have e := bounds h hr.2 hu hv
  exact ⟨(mul_le_mul_of_nonneg_right p (abs_nonneg _)).trans e.1,
    e.2.trans (mul_le_mul_of_nonneg_right t (abs_nonneg _))⟩

end Optimal

section Exact

open Set

/-- This algebraic inverse is used on the attainable interval only. -/
def raw (B y : ℝ) :=
  (1-Real.sqrt (1-4*product B 0*(Real.exp y-1)))/2

/-- The two ends of the feasible measurement interval after intersecting
the observation with the admissible data. -/
def floorReading (l : ℝ) := max l 0
def ceilReading (B R u : ℝ) := min u (rise B R)

variable {B R y t : ℝ}

theorem raw_rise (h : 0 < B) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    raw B (rise B t) = t := by
  have z := product_pos h (u := 0) ⟨le_rfl,by norm_num⟩
  have d : 1-4*product B 0*(product B t / product B 0 - 1) = (1-2*t)^2 := by
    have e : product B 0 * (product B t / product B 0 - 1) = (t-0)*(1-0-t) := by
      rw [mul_sub,mul_div_cancel₀ _ z.ne',mul_one,product_step]
    rw [mul_assoc,e]
    ring
  rw [raw,rise,Real.exp_log (div_pos (product_pos h ht) z),d,Real.sqrt_sq (by linarith only [ht.2])]
  ring

theorem range (h : 0 < B) (hr : R ∈ Icc (0:ℝ) (1/2)) :
    rise B '' Icc (0:ℝ) R = Icc 0 (rise B R) := by
  have s := Icc_subset_Icc_right (a := (0:ℝ)) hr.2
  have z := product_pos h (u := 0) ⟨le_rfl,by norm_num⟩
  have c : Continuous (product B) := by unfold product;fun_prop
  have ht : ContinuousOn (rise B) (Icc 0 R) :=
    (c.continuousOn.div_const _).log fun u hu => (div_pos (product_pos h (s hu)) z).ne'
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩
    have t := (rise_strict h).monotoneOn
    exact ⟨(rise_zero h).symm.le.trans (t ⟨le_rfl,by norm_num⟩ (s hu) hu.1),
      t (s hu) hr hu.2⟩
  have i := intermediate_value_Icc hr.1 ht
  rwa [rise_zero h] at i

theorem from_data (h : 0 < B) (hr : R ∈ Icc (0:ℝ) (1/2))
    (hy : y ∈ Icc (0:ℝ) (rise B R)) : raw B y ∈ Icc 0 R ∧ rise B (raw B y) = y := by
  rw [← range h hr] at hy
  obtain ⟨u,hu,rfl⟩ := hy
  rw [raw_rise h (Icc_subset_Icc_right hr.2 hu)]
  exact ⟨hu,rfl⟩

theorem strip (h : 0 < B) (hr : R ∈ Icc (0:ℝ) (1/2)) (l u : ℝ)
    (ok : floorReading l ≤ ceilReading B R u) :
    let m := raw B (floorReading l)
    let n := raw B (ceilReading B R u)
    m ≤ n ∧ ∀ z, (z ∈ Icc (0:ℝ) R ∧ rise B z ∈ Icc l u) ↔ z ∈ Icc m n := by
  have k : 0 ≤ floorReading l := le_max_right _ _
  have j : ceilReading B R u ≤ rise B R := min_le_right _ _
  obtain ⟨hm,em⟩ := from_data h hr ⟨k,ok.trans j⟩
  obtain ⟨hn,en⟩ := from_data h hr ⟨k.trans ok,j⟩
  have s := Icc_subset_Icc_right (a := (0:ℝ)) hr.2
  have e := rise_strict h
  dsimp only
  refine ⟨(e.le_iff_le (s hm) (s hn)).mp (by rwa [em,en]),fun z => ?_⟩
  constructor
  · rintro ⟨hz,hy⟩
    have hi : rise B z ∈ Icc 0 (rise B R) := (range h hr) ▸ Set.mem_image_of_mem _ hz
    rw [Set.mem_Icc,← e.le_iff_le (s hm) (s hz),← e.le_iff_le (s hz) (s hn),em,en]
    exact ⟨max_le hy.1 hi.1,le_min hy.2 hi.2⟩
  intro hz
  have ht := Icc_subset_Icc hm.1 hn.2 hz
  have a := (e.le_iff_le (s hm) (s ht)).mpr hz.1
  have b := (e.le_iff_le (s ht) (s hn)).mpr hz.2
  rw [em] at a
  rw [en] at b
  exact ⟨ht,(le_max_left _ _).trans a,b.trans (min_le_left _ _)⟩

end Exact

section Reach

open Set

def limit (b M Q : ℝ) (x : X) := (Trigger.amp b M Q x)^2

/-- All recorded values are increments over the known stopped state
at the same site and on the same side of the front. -/
def possible (q : Shock.Strength) (M Y Z b a : ℝ) (c : Bool) (x : X) (l u m : ℝ) :=
  ∃ w, Ignition.Fitted (background q M Y Z b a) liquid solid b M q.Q 0 w ∧
    read q M Y Z b a 0 w c x ∈ Icc l u ∧ w x = m

def interval (B R l u : ℝ) :=
  Icc (raw B (floorReading l)) (raw B (ceilReading B R u))

theorem limit_bound (b M Q : ℝ) (x : X) :
    limit b M Q x ∈ Icc (0:ℝ) (1/2) := by
  have h := Trigger.amp_bounds b M Q x
  exact ⟨sq_nonneg _,(pow_le_pow_left₀ h.1 h.2 2).trans (by norm_num)⟩

variable (q : Shock.Strength) (M Y Z : ℝ) {b a : ℝ} (c : Bool) {x : X}

theorem any_law (b a : ℝ) {δ : ℝ} {w : Scalar}
    (h : Ignition.History b M q.Q δ w) (hd : 0 ≤ δ) (hu : δ ≤ 1/4) (ht : 0 ≤ x 0) :
    let B := Ignition.base b x
    read q M Y Z b a δ w c x = rise B (w x) ∧
    raw B (read q M Y Z b a δ w c x) = w x := by
  obtain ⟨t,s⟩ := Ignition.dominant h hd ht
  have e : w x ∈ Icc (0:ℝ) (1/2) := ⟨t,s.trans
    ((Trigger.path_le b M q.Q hu x).trans (by norm_num))⟩
  dsimp only
  rw [read_eq q M Y Z b a δ w c ht e,raw_rise (Ignition.base_pos ht) e]
  exact ⟨rfl,rfl⟩

theorem attainable (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ x 0) (l u m : ℝ) :
    possible q M Y Z b a c x l u m ↔
      m ∈ Icc 0 (limit b M q.Q x) ∧ rise (Ignition.base b x) m ∈ Icc l u := by
  have j := solution q M Y Z hb ha
  have t := pair q M Y Z b a
  constructor
  · rintro ⟨w,hw,d,rfl⟩
    have h := (Ignition.fitted_iff t j (zones q M Y Z b a)).mp hw
    exact ⟨(Ignition.attainable b M q.Q x ht).mp ⟨w,h,rfl⟩,
      (any_law q M Y Z c b a h le_rfl (by norm_num) ht).1 ▸ d⟩
  rintro ⟨m₁,m₂⟩
  obtain ⟨w,hw,rfl⟩ := (Ignition.attainable b M q.Q x ht).mpr m₁
  refine ⟨w,Ignition.fit t j hw,?_,rfl⟩
  rw [(any_law q M Y Z c b a hw le_rfl (by norm_num) ht).1]
  exact m₂

theorem feasible (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ x 0) (l u : ℝ) :
    (∃ m, possible q M Y Z b a c x l u m) ↔
    floorReading l ≤ ceilReading (Ignition.base b x) (limit b M q.Q x) u := by
  have r := limit_bound b M q.Q x
  have t : 0 < Ignition.base b x := Ignition.base_pos ht
  constructor
  · rintro ⟨m,e⟩
    obtain ⟨a₁,a₂⟩ := (attainable q M Y Z c hb ha ht l u m).mp e
    have y := Set.mem_image_of_mem (rise (Ignition.base b x)) a₁
    rw [range t r] at y
    exact (max_le a₂.1 y.1).trans (le_min a₂.2 y.2)
  intro k
  have v := strip t r l u k
  exact ⟨_,(attainable q M Y Z c hb ha ht l u _).mpr ((v.2 _).mpr ⟨le_rfl,v.1⟩)⟩

theorem envelope (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ x 0) (l u : ℝ)
    (ok : floorReading l ≤ ceilReading (Ignition.base b x) (limit b M q.Q x) u)
    (m : ℝ) :
    possible q M Y Z b a c x l u m ↔
      m ∈ interval (Ignition.base b x) (limit b M q.Q x) l u :=
  (attainable q M Y Z c hb ha ht l u m).trans ((strip (Ignition.base_pos ht)
    (limit_bound b M q.Q x) l u ok).2 m)

end Reach

section Recovery

open Set

variable (q : Shock.Strength) (M Y Z : ℝ) {b a : ℝ} (c : Bool) {x : X}

/-- Sharp secant bounds for actual solutions. Endpoints agree at
inactive sites, where there is no condition on the constants. -/
theorem best_readout (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ x 0)
    (hr : 0 < limit b M q.Q x) (m L : ℝ) :
    let g := background q M Y Z b a
    let s := fun w => read q M Y Z b a 0 w c x
    let B := Ignition.base b x
    (∀ w v, Ignition.Fitted g liquid solid b M q.Q 0 w →
      Ignition.Fitted g liquid solid b M q.Q 0 v →
      m * |v x-w x| ≤ |s v-s w| ∧ |s v-s w| ≤ L * |v x-w x|) ↔
      m ≤ slope B (limit b M q.Q x) ∧ slope B 0 ≤ L := by
  have j := solution q M Y Z hb ha
  have t := pair q M Y Z b a
  have p : 0 < Ignition.base b x := Ignition.base_pos ht
  have l := limit_bound b M q.Q x
  have r := best p (R := limit b M q.Q x) ⟨hr,l.2⟩ m L
  dsimp only
  rw [← r]
  constructor
  · intro f u hu y hy
    obtain ⟨w,hw,rfl⟩ := (Ignition.attainable b M q.Q x ht).mpr hu
    obtain ⟨v,hv,rfl⟩ := (Ignition.attainable b M q.Q x ht).mpr hy
    have a₁ := f w v (Ignition.fit t j hw) (Ignition.fit t j hv)
    rw [(any_law q M Y Z c b a hw le_rfl (by norm_num) ht).1,
      (any_law q M Y Z c b a hv le_rfl (by norm_num) ht).1] at a₁
    exact a₁
  intro f w v h₁ h₂
  have hw := (Ignition.fitted_iff t j (zones q M Y Z b a)).mp h₁
  have hv := (Ignition.fitted_iff t j (zones q M Y Z b a)).mp h₂
  rw [(any_law q M Y Z c b a hw le_rfl (by norm_num) ht).1,
    (any_law q M Y Z c b a hv le_rfl (by norm_num) ht).1]
  exact f _ ((Ignition.attainable b M q.Q x ht).mp ⟨w,hw,rfl⟩)
    _ ((Ignition.attainable b M q.Q x ht).mp ⟨v,hv,rfl⟩)

theorem center_error (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ x 0) (l u : ℝ)
    (ok : floorReading l ≤ ceilReading (Ignition.base b x) (limit b M q.Q x) u)
    (z r : ℝ) :
    let B := Ignition.base b x
    let R := limit b M q.Q x
    let m := raw B (floorReading l)
    let n := raw B (ceilReading B R u)
    (∀ v, possible q M Y Z b a c x l u v → |z-v| ≤ r) ↔
      n-r ≤ z ∧ z ≤ m+r := by
  let B := Ignition.base b x
  let R := limit b M q.Q x
  let m := raw B (floorReading l)
  let n := raw B (ceilReading B R u)
  have t : m ≤ n := (strip (Ignition.base_pos ht) (limit_bound b M q.Q x) l u ok).1
  simp only [envelope q M Y Z c hb ha ht l u ok]
  constructor
  · intro h
    have e := abs_le.mp (h m ⟨le_rfl,t⟩)
    have j := abs_le.mp (h n ⟨t,le_rfl⟩)
    exact ⟨by change n-r ≤ z; linarith only [j.1],by change z ≤ m+r; linarith only [e.2]⟩
  rintro ⟨d,e⟩ v hv
  change v ∈ Icc m n at hv
  change n-r ≤ z at d
  change z ≤ m+r at e
  rw [abs_le]
  constructor <;> linarith only [d,e,hv.1,hv.2]

/-- Requiring the center to lie on a full coupled solution costs nothing
for recovery of either member's internal energy at this site. -/
theorem minimax (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ x 0) (l u : ℝ)
    (ok : floorReading l ≤ ceilReading (Ignition.base b x) (limit b M q.Q x) u)
    (r : ℝ) :
    let B := Ignition.base b x
    let R := limit b M q.Q x
    let m := raw B (floorReading l)
    let n := raw B (ceilReading B R u)
    let C := possible q M Y Z b a c x l u
    (∃ z, C z ∧ ∀ v, C v → |z-v| ≤ r) ↔ (n-m)/2 ≤ r := by
  let B := Ignition.base b x
  let R := limit b M q.Q x
  let m := raw B (floorReading l)
  let n := raw B (ceilReading B R u)
  have t : m ≤ n := (strip (Ignition.base_pos ht) (limit_bound b M q.Q x) l u ok).1
  constructor
  · rintro ⟨z,_,e⟩
    obtain ⟨p,k⟩ := (center_error q M Y Z c hb ha ht l u ok z r).mp e
    linarith only [p,k]
  intro j
  refine ⟨(m+n)/2,(envelope q M Y Z c hb ha ht l u ok _).mpr ?_,
    (center_error q M Y Z c hb ha ht l u ok _ r).mpr ?_⟩
  · change (m+n)/2 ∈ Icc m n
    constructor <;> linarith only [t]
  change (n-m)/2 ≤ r at j
  change n-r ≤ (m+n)/2 ∧ (m+n)/2 ≤ m+r
  constructor <;> linarith only [j]

end Recovery

section Tube

open Set

def floorSlope (b : ℝ) := slope (1+b^2) (1/64)

theorem slope_base {B C u : ℝ} (h : 0 < B) (a : B ≤ C) (hu : u ∈ Icc (0:ℝ) (1/2)) :
    slope C u ≤ slope B u := by
  apply div_le_div₀ (by linarith only [hu.2]) le_rfl (product_pos h hu)
  exact mul_le_mul (add_le_add a le_rfl) (add_le_add a le_rfl)
    (by linarith only [h,hu.2]) (by linarith only [a,h,hu.1])

variable {b M Q : ℝ}

theorem floor_pos (b : ℝ) : 0 < floorSlope b :=
  slope_pos (by positivity) (by constructor <;> norm_num)

theorem tube_slope {x : X} (hx : x ∈ Trigger.tube b M Q) :
    floorSlope b ≤ slope (Ignition.base b x) (limit b M Q x) ∧
    slope (Ignition.base b x) 0 ≤ 1/2 := by
  have p : 0 < Ignition.base b x := Ignition.base_pos hx.1.1
  have r := limit_bound b M Q x
  have e : Ignition.base b x ≤ 1+b^2 := add_le_add le_rfl
    (mul_le_of_le_one_right (sq_nonneg _) hx.1.2)
  have z : 1 ≤ Ignition.base b x :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hx.1.1)
  have u : limit b M Q x ≤ 1/64 := by
    have h := pow_le_pow_left₀ (Trigger.amp_bounds b M Q x).1 (Trigger.amp_tube b M Q hx) 2
    exact h.trans (by norm_num)
  constructor
  · exact (slope_base p e (u := 1/64) (by constructor <;> norm_num)).trans
      (slope_anti p r (by constructor <;> norm_num) u)
  exact (slope_base one_pos z (u := 0) ⟨le_rfl,by norm_num⟩).trans
    (by norm_num [slope,product])

def central (M Q t : ℝ) : X := ![t,M*t-Q,0,0]

theorem central_live (b M Q : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    central M Q t ∈ Trigger.tube b M Q ∧ 0 < limit b M Q (central M Q t) := by
  have l : Trigger.label b M Q (central M Q t) = 0 := by
    funext i
    fin_cases i <;> simp [central,Trigger.label]
  refine ⟨⟨⟨ht.1.le,ht.2.le⟩,fun i => by simp [l]⟩,?_⟩
  have z : Trigger.beta b M Q (central M Q t) = 1/4 := by
    simp [Trigger.beta,l,Trigger.gate]
  rw [limit,Trigger.amp,z]
  change 0 < (1/4 * t^2 / (1+t^2))^2
  have := ht.1
  positivity

theorem tube_ae_le {f g : Scalar} (hf : ContinuousOn f (Trigger.tube b M Q))
    (hg : ContinuousOn g (Trigger.tube b M Q))
    (h : ∀ᵐ x ∂volume.restrict (Trigger.tube b M Q), f x ≤ g x) :
    ∀ x ∈ Trigger.tube b M Q, f x ≤ g x := by
  intro x hx
  have e : (fun y => max (f y) (g y)) =ᵐ[volume.restrict (Trigger.tube b M Q)] g :=
    h.mono fun _ hy => max_eq_right hy
  exact max_eq_right_iff.mp
    (Measure.eqOn_of_ae_eq e (hf.sup hg) hg (Trigger.tube_dense b M Q) hx)

end Tube

section Effective

open Set

/-- Bounds on differences of raw total entropy densities. The
measure is restricted to the tube. Each comparison uses only the
cell physically occupied at that point. -/
def Gains (q : Shock.Strength) (M Y Z b a m L : ℝ) :=
  let g := background q M Y Z b a
  ∀ w v, Ignition.Fitted g liquid solid b M q.Q 0 w →
    Ignition.Fitted g liquid solid b M q.Q 0 v →
      ∀ᵐ x ∂volume.restrict (Trigger.tube b M q.Q), ∀ c, x ∈ g.geo.cell c →
        let Δ := total (flow q M Y Z b a 0 v) c 0 x - total (flow q M Y Z b a 0 w) c 0 x
        m * |v x - w x| ≤ |Δ| ∧ |Δ| ≤ L * |v x - w x|

variable {q : Shock.Strength} {M Y Z b a m L : ℝ}

theorem gains_everywhere (hb : 0 ≤ b) (ha : 0 ≤ a) (f : Gains q M Y Z b a m L)
    (c : Bool) {x : X} (hx : x ∈ Trigger.tube b M q.Q) (w v : Scalar)
    (hw : Ignition.Fitted (background q M Y Z b a) liquid solid b M q.Q 0 w)
    (hv : Ignition.Fitted (background q M Y Z b a) liquid solid b M q.Q 0 v) :
    let Δ := read q M Y Z b a 0 v c x - read q M Y Z b a 0 w c x
    m * |v x - w x| ≤ |Δ| ∧ |Δ| ≤ L * |v x - w x| := by
  let s := Trigger.tube b M q.Q
  let A := fun z : X => |v z-w z|
  let D := fun z : X => |total (flow q M Y Z b a 0 v) c 0 z -
    total (flow q M Y Z b a 0 w) c 0 z|
  have j := solution q M Y Z hb ha
  have t := pair q M Y Z b a
  have p := (Ignition.fitted_iff t j (zones q M Y Z b a)).mp hw
  have u := (Ignition.fitted_iff t j (zones q M Y Z b a)).mp hv
  have cover := j.cover
  rw [zones,Measure.restrict_univ] at cover
  have h : ∀ᵐ z ∂volume.restrict s, m * A z ≤ D z ∧ D z ≤ L * A z := by
    filter_upwards [ae_restrict_mem (Trigger.tube_closed b M q.Q).measurableSet,
      ae_restrict_of_ae (s := s) cover,f w v hw hv] with z hz hk he
    obtain ⟨d,hd⟩ := hk.exists
    have e : total (flow q M Y Z b a 0 v) c 0 z - total (flow q M Y Z b a 0 w) c 0 z =
        total (flow q M Y Z b a 0 v) d 0 z - total (flow q M Y Z b a 0 w) d 0 z := by
      have e : read q M Y Z b a 0 v c z - read q M Y Z b a 0 w c z =
          read q M Y Z b a 0 v d z - read q M Y Z b a 0 w d z := by
        rw [(any_law q M Y Z c b a u le_rfl (by norm_num) hz.1.1).1,
          (any_law q M Y Z c b a p le_rfl (by norm_num) hz.1.1).1,
          (any_law q M Y Z d b a u le_rfl (by norm_num) hz.1.1).1,
          (any_law q M Y Z d b a p le_rfl (by norm_num) hz.1.1).1]
      simpa only [read,sub_sub_sub_cancel_right] using e
    dsimp only [D]
    rw [e]
    exact he d hd
  have ha₁ : ContinuousOn A s := (u.smooth.continuous.sub p.smooth.continuous).abs.continuousOn
  have hd₁ : ContinuousOn D s := by
    intro y hy
    have a₁ := (total_regular Y Z hb ha u le_rfl (by norm_num) hy.1.1 c 0).continuousAt
    have a₂ := (total_regular Y Z hb ha p le_rfl (by norm_num) hy.1.1 c 0).continuousAt
    exact (a₁.sub a₂).abs.continuousWithinAt
  simp only [read,sub_sub_sub_cancel_right]
  exact ⟨tube_ae_le (continuousOn_const.mul ha₁) hd₁ (h.mono fun _ y => y.1) x hx,
    tube_ae_le hd₁ (continuousOn_const.mul ha₁) (h.mono fun _ y => y.2) x hx⟩

theorem site_gain (hb : 0 ≤ b) (ha : 0 ≤ a) (f : Gains q M Y Z b a m L)
    {x : X} (hx : x ∈ Trigger.tube b M q.Q) (hr : 0 < limit b M q.Q x) :
    m ≤ slope (Ignition.base b x) (limit b M q.Q x) ∧ slope (Ignition.base b x) 0 ≤ L :=
  (best_readout q M Y Z false hb ha hx.1.1 hr m L).mp (gains_everywhere hb ha f false hx)

end Effective

section Extremal

open Set

variable {q : Shock.Strength} {M Y Z b a m L : ℝ}

theorem gains_necessary (hb : 0 ≤ b) (ha : 0 ≤ a) (f : Gains q M Y Z b a m L) :
    m ≤ floorSlope b ∧ 1/2 ≤ L := by
  constructor
  · have e : limit b M q.Q (Trigger.terminal M q.Q) = 1/64 := by
      rw [limit,Trigger.amp_center b M q.Q rfl rfl rfl rfl]
      norm_num
    have t := (site_gain hb ha f (Trigger.terminal_mem b M q.Q)
      (by rw [e];norm_num)).1
    rw [e,Ignition.base,show Trigger.terminal M q.Q 0 = 1 from rfl,mul_one] at t
    exact t
  have u : ContinuousAt (fun t : ℝ => 1 / ((1+b^2*t)*(1+b^2*t+1))) 0 := by
    fun_prop (disch := norm_num)
  have v := u.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have p : 1 / ((1+b^2*0)*(1+b^2*0+1)) ≤ L := by
    apply le_of_tendsto v
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    obtain ⟨a₁,a₂⟩ := central_live b M q.Q ht
    have r := (site_gain hb ha f a₁ a₂).2
    simpa only [slope,product_zero,Ignition.base,mul_zero,sub_zero] using r
  norm_num at p ⊢
  exact p

theorem gains_sufficient (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hm : m ≤ floorSlope b) (hl : 1/2 ≤ L) : Gains q M Y Z b a m L := by
  intro w v hw hv
  have j := solution q M Y Z hb ha
  have t := pair q M Y Z b a
  have p := (Ignition.fitted_iff t j (zones q M Y Z b a)).mp hw
  have u := (Ignition.fitted_iff t j (zones q M Y Z b a)).mp hv
  filter_upwards [ae_restrict_mem (Trigger.tube_closed b M q.Q).measurableSet] with x hx c _
  have i := (Ignition.attainable b M q.Q x hx.1.1).mp ⟨w,p,rfl⟩
  have k := (Ignition.attainable b M q.Q x hx.1.1).mp ⟨v,u,rfl⟩
  have e := bounds (B := Ignition.base b x) (Ignition.base_pos hx.1.1)
    (limit_bound b M q.Q x).2 i k
  have h := tube_slope hx
  have d := (any_law q M Y Z c b a u le_rfl (by norm_num) hx.1.1).1
  have y := (any_law q M Y Z c b a p le_rfl (by norm_num) hx.1.1).1
  have r := congrArg₂ (· - ·) d y
  simp only [read,sub_sub_sub_cancel_right] at r
  dsimp only
  rw [r]
  exact ⟨(mul_le_mul_of_nonneg_right (hm.trans h.1) (abs_nonneg _)).trans e.1,
    e.2.trans (mul_le_mul_of_nonneg_right (h.2.trans hl) (abs_nonneg _))⟩

theorem tube_best (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (m L : ℝ) :
    Gains q M Y Z b a m L ↔ m ≤ floorSlope b ∧ 1/2 ≤ L :=
  ⟨gains_necessary hb ha,fun h => gains_sufficient hb ha h.1 h.2⟩

theorem inverse_gain (b : ℝ) :
    (floorSlope b)⁻¹ = (32/31) * (1+b^2+1/64) * (1+b^2+63/64) := by
  rw [floorSlope,slope,inv_div,product]
  ring

end Extremal


end Kasumi.Onset.Entropy

end

#print axioms Kasumi.Onset.Entropy.slide_constant
#print axioms Kasumi.Onset.Entropy.mixed_diff
#print axioms Kasumi.Onset.Entropy.read_eq
#print axioms Kasumi.Onset.Entropy.product_zero
#print axioms Kasumi.Onset.Entropy.product_step
#print axioms Kasumi.Onset.Entropy.product_pos
#print axioms Kasumi.Onset.Entropy.product_strict
#print axioms Kasumi.Onset.Entropy.rise_strict
#print axioms Kasumi.Onset.Entropy.rise_zero
#print axioms Kasumi.Onset.Entropy.rise_diff
#print axioms Kasumi.Onset.Entropy.secant
#print axioms Kasumi.Onset.Entropy.slope_pos
#print axioms Kasumi.Onset.Entropy.slope_anti
#print axioms Kasumi.Onset.Entropy.slope_cont
#print axioms Kasumi.Onset.Entropy.ordered_bounds
#print axioms Kasumi.Onset.Entropy.bounds
#print axioms Kasumi.Onset.Entropy.best
#print axioms Kasumi.Onset.Entropy.raw_rise
#print axioms Kasumi.Onset.Entropy.range
#print axioms Kasumi.Onset.Entropy.from_data
#print axioms Kasumi.Onset.Entropy.strip
#print axioms Kasumi.Onset.Entropy.limit_bound
#print axioms Kasumi.Onset.Entropy.any_law
#print axioms Kasumi.Onset.Entropy.attainable
#print axioms Kasumi.Onset.Entropy.feasible
#print axioms Kasumi.Onset.Entropy.envelope
#print axioms Kasumi.Onset.Entropy.best_readout
#print axioms Kasumi.Onset.Entropy.center_error
#print axioms Kasumi.Onset.Entropy.minimax
#print axioms Kasumi.Onset.Entropy.slope_base
#print axioms Kasumi.Onset.Entropy.floor_pos
#print axioms Kasumi.Onset.Entropy.tube_slope
#print axioms Kasumi.Onset.Entropy.central_live
#print axioms Kasumi.Onset.Entropy.tube_ae_le
#print axioms Kasumi.Onset.Entropy.gains_everywhere
#print axioms Kasumi.Onset.Entropy.site_gain
#print axioms Kasumi.Onset.Entropy.gains_necessary
#print axioms Kasumi.Onset.Entropy.gains_sufficient
#print axioms Kasumi.Onset.Entropy.tube_best
#print axioms Kasumi.Onset.Entropy.inverse_gain
