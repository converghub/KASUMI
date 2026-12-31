import GeneralConservative
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-! A conservative transfer on a shearing tube. The wall is material,
and the center of the tube meets the moving shock at time one. -/
noncomputable section
namespace Kasumi.Trigger
open Coupled General
variable (b U Q : ℝ)

def label (x : X) : Vec := ![x 1 - (U+b*x 2)*x 0 + Q,x 2,x 3]
def wall (x : X) := ∃ i, |label b U Q x i| = 1

def gate (y : ℝ) := ((1-y^2)/(1+y^2))^2
def beta (x : X) := (1/4:ℝ) * ∏ i, gate (label b U Q x i)
def amp (x : X) := beta b U Q x * (x 0)^2 / (1+(x 0)^2)
def speed (x : X) := beta b U Q x * (2*x 0) / (1+(x 0)^2)^2
def path (δ : ℝ) (x : X) := (amp b U Q x)^2 + 2*δ*amp b U Q x
def law (δ : ℝ) (x : X) (cold hot : ℝ) :=
  2 * speed b U Q x * Real.sqrt (δ^2 + min 1 (max ((cold-hot+1)/2) 0)) *
    min 1 (max 0 (2*(hot-cold)))
def power (δ : ℝ) (x : X) := 2 * speed b U Q x * (δ + amp b U Q x)

theorem label_c1 : ContDiff ℝ 1 (label b U Q) := by
  apply contDiff_pi.mpr
  intro i
  have d (j : Slot) : ContDiff ℝ 1 (fun x : X => x j) := contDiff_apply ℝ ℝ j
  fin_cases i
  · exact ((d 1).sub ((contDiff_const.add (contDiff_const.mul (d 2))).mul (d 0))).add
      contDiff_const
  · exact d 2
  · exact d 3

theorem gate_c1 : ContDiff ℝ 1 gate := by
  have d : ContDiff ℝ 1 (fun y : ℝ => y^2) := contDiff_id.pow 2
  exact ((contDiff_const.sub d).div (contDiff_const.add d)
    (fun y => ne_of_gt (by positivity))).pow 2

theorem beta_c1 : ContDiff ℝ 1 (beta b U Q) := by
  have h (i : Axis) := gate_c1.comp (contDiff_pi.mp (label_c1 b U Q) i)
  unfold beta
  simp only [Fin.prod_univ_three]
  exact contDiff_const.mul (((h 0).mul (h 1)).mul (h 2))

theorem amp_c1 : ContDiff ℝ 1 (amp b U Q) := by
  have d := (contDiff_apply ℝ ℝ (0:Slot) (n := 1)).pow 2
  exact ((beta_c1 b U Q).mul d).div (contDiff_const.add d)
    (fun x => ne_of_gt (by positivity))

theorem speed_c1 : ContDiff ℝ 1 (speed b U Q) := by
  have d := contDiff_apply ℝ ℝ (0:Slot) (n := 1)
  exact ((beta_c1 b U Q).mul (contDiff_const.mul d)).div
    ((contDiff_const.add (d.pow 2)).pow 2) (fun x => ne_of_gt (by positivity))

theorem path_c1 (δ : ℝ) : ContDiff ℝ 1 (path b U Q δ) :=
  ((amp_c1 b U Q).pow 2).add (contDiff_const.mul (amp_c1 b U Q))

theorem power_c1 (δ : ℝ) : ContDiff ℝ 1 (power b U Q δ) :=
  (contDiff_const.mul (speed_c1 b U Q)).mul (contDiff_const.add (amp_c1 b U Q))

theorem law_continuous (δ : ℝ) :
    Continuous (fun z : X × ℝ × ℝ => law b U Q δ z.1 z.2.1 z.2.2) := by
  have dc : Continuous (fun z : X × ℝ × ℝ => z.2.1) := continuous_fst.comp continuous_snd
  have dh : Continuous (fun z : X × ℝ × ℝ => z.2.2) := continuous_snd.comp continuous_snd
  exact ((continuous_const.mul ((speed_c1 b U Q).continuous.comp continuous_fst)).mul
    (continuous_const.add (continuous_const.min
      ((((dc.sub dh).add continuous_const).div_const 2).max continuous_const))).sqrt).mul
    (continuous_const.min (continuous_const.max (continuous_const.mul (dh.sub dc))))

def tangent (x : X) := basis 0 + (U+b*x 2) • basis 1

theorem label_along (x : X) (s : ℝ) :
    label b U Q (x + s • tangent b U x) = label b U Q x := by
  funext j
  fin_cases j <;> simp +decide [tangent,basis,label,Pi.single_apply]
  ring

theorem beta_along (x : X) (s : ℝ) :
    beta b U Q (x + s • tangent b U x) = beta b U Q x := by
  simp only [beta,label_along]

theorem amp_along (x : X) :
    HasDerivAt (fun s : ℝ => amp b U Q (x + s • tangent b U x))
      (speed b U Q x) 0 := by
  have e (s : ℝ) : (x + s • tangent b U x) 0 = x 0 + s := by
    simp [tangent,basis,Pi.single_apply]
  have d := ((hasDerivAt_id' (0:ℝ)).const_add (x 0)).pow 2
  simp only [amp,beta_along,e]
  refine ((d.const_mul (beta b U Q x)).div (d.const_add 1) (by positivity)).congr_deriv ?_
  simp only [speed,add_zero]
  ring

theorem amp_rate (x : X) :
    dx 0 (amp b U Q) x + (U+b*x 2)*dx 1 (amp b U Q) x = speed b U Q x := by
  have df := (amp_c1 b U Q).differentiable le_rfl x
  have h := HasDerivAt.unique (df.hasFDerivAt.hasLineDerivAt (tangent b U x))
    (amp_along b U Q x)
  simpa only [tangent,dx,map_add,map_smul,smul_eq_mul] using h

theorem path_along (δ : ℝ) (x : X) :
    HasDerivAt (fun s : ℝ => path b U Q δ (x + s • tangent b U x))
      (power b U Q δ x) 0 := by
  have d := amp_along b U Q x
  refine ((d.pow 2).add (d.const_mul (2*δ))).congr_deriv ?_
  simp only [zero_smul,add_zero,power]
  ring

theorem path_rate (δ : ℝ) (x : X) :
    dx 0 (path b U Q δ) x + (U+b*x 2)*dx 1 (path b U Q δ) x = power b U Q δ x := by
  have df := (path_c1 b U Q δ).differentiable le_rfl x
  have h := HasDerivAt.unique (df.hasFDerivAt.hasLineDerivAt (tangent b U x))
    (path_along b U Q δ x)
  simpa only [tangent,dx,map_add,map_smul,smul_eq_mul] using h

theorem gate_bounds (t : ℝ) : 0 ≤ gate t ∧ gate t ≤ 1 := by
  refine ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr ?_⟩
  rw [abs_div,abs_of_pos (by positivity : 0 < 1+t^2),div_le_iff₀ (by positivity),one_mul,abs_le]
  constructor <;> linarith [sq_nonneg t]

theorem beta_bounds (x : X) : 0 ≤ beta b U Q x ∧ beta b U Q x ≤ 1/4 := by
  unfold beta
  have ha (i : Axis) := gate_bounds (label b U Q x i)
  exact ⟨mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ => (ha i).1),
    mul_le_of_le_one_right (by norm_num)
      (Finset.prod_le_one (fun i _ => (ha i).1) (fun i _ => (ha i).2))⟩

theorem amp_bounds (x : X) : 0 ≤ amp b U Q x ∧ amp b U Q x ≤ 1/4 := by
  obtain ⟨hl,hu⟩ := beta_bounds b U Q x
  unfold amp
  refine ⟨by positivity,le_trans ((div_le_iff₀ (by positivity)).mpr ?_) hu⟩
  linarith only [hl]

theorem speed_bound (x : X) : |speed b U Q x| ≤ 1/4 := by
  obtain ⟨hl,hu⟩ := beta_bounds b U Q x
  have h : |2*x 0| ≤ 1+(x 0)^2 := by
    rw [abs_le]
    constructor
    · linarith only [sq_nonneg (x 0+1)]
    · linarith only [sq_nonneg (x 0-1)]
  have e : |2*x 0| ≤ (1+(x 0)^2)^2 :=
    h.trans (by nlinarith only [sq_nonneg (x 0),sq_nonneg ((x 0)^2)])
  have hd := abs_of_nonneg (sq_nonneg (1+(x 0)^2))
  rw [speed,abs_div,abs_mul,abs_of_nonneg hl,hd,
    div_le_iff₀ (by positivity)]
  exact mul_le_mul hu e (abs_nonneg _) (by norm_num)

theorem speed_nonneg {x : X} (ht : 0 ≤ x 0) : 0 ≤ speed b U Q x :=
  div_nonneg (mul_nonneg (beta_bounds b U Q x).1 (mul_nonneg (by norm_num) ht)) (sq_nonneg _)

theorem path_nonneg {δ : ℝ} (hd : 0 ≤ δ) (x : X) : 0 ≤ path b U Q δ x := by
  have h := (amp_bounds b U Q x).1
  unfold path
  positivity

theorem path_le {δ : ℝ} (hu : δ ≤ 1/4) (x : X) : path b U Q δ x ≤ 3/16 := by
  obtain ⟨h,k⟩ := amp_bounds b U Q x
  unfold path
  nlinarith only [h,k,mul_le_mul_of_nonneg_right hu h]

theorem path_bounds {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/4) (x : X) :
    0 ≤ path b U Q δ x ∧ path b U Q δ x ≤ 3/16 :=
  ⟨path_nonneg b U Q hd x,path_le b U Q hu x⟩

theorem power_bound {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/4) (x : X) :
    |power b U Q δ x| ≤ 1/4 := by
  obtain ⟨h,k⟩ := amp_bounds b U Q x
  rw [power,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg (add_nonneg hd h)]
  have he : 2 * |speed b U Q x| ≤ 1/2 := by linarith [speed_bound b U Q x]
  exact (mul_le_mul he (show δ + amp b U Q x ≤ 1/2 by linarith only [hu,k]) (add_nonneg hd h)
    (by norm_num)).trans (by norm_num)

theorem gate_wall {y : ℝ} (h : |y| = 1) : gate y = 0 := by
  have h₁ : y^2 = 1 := by rw [← sq_abs,h,one_pow]
  simp [gate,h₁]

theorem beta_wall {x : X} (h : wall b U Q x) : beta b U Q x = 0 := by
  obtain ⟨j,hj⟩ := h
  rw [beta,Finset.prod_eq_zero (Finset.mem_univ j) (gate_wall hj),mul_zero]

theorem amp_trace {x : X} (h : x 0 = 0 ∨ wall b U Q x) : amp b U Q x = 0 := by
  rcases h with a|a
  · simp [amp,a]
  · simp [amp,beta_wall b U Q a]

theorem speed_trace {x : X} (h : x 0 = 0 ∨ wall b U Q x) : speed b U Q x = 0 := by
  rcases h with a|a
  · simp [speed,a]
  · simp [speed,beta_wall b U Q a]

theorem path_trace (δ : ℝ) {x : X} (h : x 0 = 0 ∨ wall b U Q x) : path b U Q δ x = 0 := by
  simp [path,amp_trace b U Q h]

theorem power_trace (δ : ℝ) {x : X} (h : x 0 = 0 ∨ wall b U Q x) : power b U Q δ x = 0 := by
  simp [power,speed_trace b U Q h]

theorem law_trace (δ : ℝ) {x : X} (h : x 0 = 0 ∨ wall b U Q x) (u v : ℝ) :
    law b U Q δ x u v = 0 := by
  simp [law,speed_trace b U Q h]

theorem label_center {x : X} (ht : x 0 = 1) (hz : x 1 = U-Q)
    (hy : x 2 = 0) (hw : x 3 = 0) : label b U Q x = 0 := by
  funext j
  fin_cases j <;> simp [label,ht,hz,hy,hw]

theorem beta_center {x : X} (ht : x 0 = 1) (hz : x 1 = U-Q)
    (hy : x 2 = 0) (hw : x 3 = 0) : beta b U Q x = 1/4 := by
  simp [beta,label_center b U Q ht hz hy hw,gate]

theorem amp_center {x : X} (ht : x 0 = 1) (hz : x 1 = U-Q)
    (hy : x 2 = 0) (hw : x 3 = 0) : amp b U Q x = 1/8 := by
  norm_num [amp,beta_center b U Q ht hz hy hw,ht]

theorem speed_center {x : X} (ht : x 0 = 1) (hz : x 1 = U-Q)
    (hy : x 2 = 0) (hw : x 3 = 0) : speed b U Q x = 1/8 := by
  norm_num [speed,beta_center b U Q ht hz hy hw,ht]

theorem path_center (δ : ℝ) {x : X} (ht : x 0 = 1) (hz : x 1 = U-Q)
    (hy : x 2 = 0) (hw : x 3 = 0) : path b U Q δ x = 1/64 + δ/4 := by
  rw [path,amp_center b U Q ht hz hy hw]
  ring

theorem power_center (δ : ℝ) {x : X} (ht : x 0 = 1) (hz : x 1 = U-Q)
    (hy : x 2 = 0) (hw : x 3 = 0) : power b U Q δ x = 1/32 + δ/4 := by
  rw [power,amp_center b U Q ht hz hy hw,speed_center b U Q ht hz hy hw]
  ring

theorem law_active {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/4) (x : X) (e : ℝ) :
    law b U Q δ x (e + path b U Q δ x) (e + (1-path b U Q δ x)) = power b U Q δ x := by
  let w := path b U Q δ x
  have hl : 0 ≤ w := path_nonneg b U Q hd x
  have he : w ≤ 3/16 := path_le b U Q hu x
  have hr : δ^2 + w = (δ + amp b U Q x)^2 := by
    unfold w path
    ring
  have ha : (e+w-(e+(1-w))+1)/2 = w := by ring
  have hb : 1 ≤ max 0 (2*(e+(1-w)-(e+w))) :=
    le_trans (by linarith only [he]) (le_max_right _ _)
  rw [law,ha,max_eq_left hl,min_eq_right (show w ≤ 1 by linarith only [he]),
    hr,Real.sqrt_sq (add_nonneg hd (amp_bounds b U Q x).1),min_eq_left hb,mul_one]
  rfl

theorem law_stopped {δ : ℝ} (hd : 0 ≤ δ) (x : X) (e : ℝ) :
    law b U Q δ x e (e+1) = 2 * speed b U Q x * δ := by
  rw [law,show e-(e+1)+1 = 0 by ring,show e+1-e = 1 by ring]
  norm_num [Real.sqrt_sq hd]

theorem stopped_bound {δ : ℝ} (hd : 0 ≤ δ) (x : X) (e : ℝ) :
    |law b U Q δ x e (e+1)| ≤ δ/2 := by
  rw [law_stopped b U Q hd,abs_mul,abs_of_nonneg hd,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_right
    (show 2 * |speed b U Q x| ≤ 1/2 by linarith [speed_bound b U Q x]) hd).trans_eq (by ring)

theorem pair_positive {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/4) (x : X) {e : ℝ} (he : 0 < e) :
    0 < e + path b U Q δ x ∧ e + path b U Q δ x < e + (1 - path b U Q δ x) := by
  exact ⟨add_pos_of_pos_of_nonneg he (path_nonneg b U Q hd x),by linarith [path_le b U Q hu x]⟩

theorem law_nonneg (δ : ℝ) {x : X} (ht : 0 ≤ x 0) (cold hot : ℝ) :
    0 ≤ law b U Q δ x cold hot := by
  have h := speed_nonneg b U Q ht
  unfold law
  positivity

theorem law_ordered (δ : ℝ) (x : X) {cold hot : ℝ} (h : hot ≤ cold) :
    law b U Q δ x cold hot = 0 := by
  have e : 2*(hot-cold) ≤ 0 := by linarith only [h]
  rw [law,max_eq_left e,min_eq_right zero_le_one,mul_zero]

theorem entropy_production (δ : ℝ) {x : X} (ht : 0 ≤ x 0)
    {cold hot : ℝ} (hc : 0 < cold) :
    0 ≤ law b U Q δ x cold hot * (1/cold - 1/hot) := by
  rcases le_total hot cold with h|h
  · rw [law_ordered b U Q δ x h,zero_mul]
  · exact mul_nonneg (law_nonneg b U Q δ ht cold hot)
      (sub_nonneg.mpr (one_div_le_one_div_of_le hc h))

section Slope
open Filter
open scoped Topology NNReal

/-- The rate depends on the two temperatures through a single scalar. -/
def active (y : ℝ) := min 1 (max y 0)
def cut (y : ℝ) := min 1 (max 0 (2-4*y))
def root (δ y : ℝ) := Real.sqrt (δ^2 + active y)
def shape (δ y : ℝ) := root δ y * cut y
def gain (δ : ℝ) := max (1/(2*δ)) (4*Real.sqrt (δ^2+1/2))
def split (y : ℝ) := (1+y,1+(1-y))

theorem law_shape (δ : ℝ) (x : X) (u v : ℝ) :
    law b U Q δ x u v = 2 * speed b U Q x * shape δ ((u-v+1)/2) := by
  simp only [law,shape,root,active,cut,show 2 - 4 * ((u-v+1)/2) = 2 * (v-u) by ring,mul_assoc]

theorem active_nonneg (y : ℝ) : 0 ≤ active y :=
  le_min zero_le_one (le_max_right _ _)

theorem active_step {y z : ℝ} (h : y ≤ z) :
    active y ≤ active z ∧ active z - active y ≤ z-y := by
  constructor
  · exact min_le_min le_rfl (max_le_max h le_rfl)
  · have a : max z 0 - max y 0 ≤ z-y :=
      (le_abs_self _).trans ((abs_max_sub_max_le_abs z y 0).trans_eq
        (abs_of_nonneg (sub_nonneg.mpr h)))
    unfold active
    rcases le_total 1 (max y 0) with g|g
    · rw [min_eq_left g]
      linarith only [h,min_le_left (1:ℝ) (max z 0)]
    · rw [min_eq_right g]
      linarith only [a,min_le_right (1:ℝ) (max z 0)]

theorem cut_bin (y : ℝ) : 0 ≤ cut y ∧ cut y ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem cut_active {y : ℝ} (h : y ≤ 1/4) : cut y = 1 :=
  min_eq_left ((show 1 ≤ 2-4*y by linarith only [h]).trans (le_max_right _ _))

theorem cut_stopped {y : ℝ} (h : 1/2 ≤ y) : cut y = 0 := by
  unfold cut
  rw [max_eq_left (show 2-4*y ≤ 0 by linarith only [h]),min_eq_right zero_le_one]

theorem cut_step {y z : ℝ} (h : y ≤ z) :
    cut z ≤ cut y ∧ cut y - cut z ≤ 4*(z-y) := by
  have e (t : ℝ) : cut t = active (2-4*t) := by simp only [cut,active,max_comm (0:ℝ)]
  rw [e,e]
  obtain ⟨m,n⟩ := active_step (show 2-4*z ≤ 2-4*y by linarith only [h])
  exact ⟨m,by linarith only [n]⟩

theorem root_mono (δ : ℝ) {y z : ℝ} (h : y ≤ z) :
    root δ y ≤ root δ z := Real.sqrt_le_sqrt (add_le_add le_rfl (active_step h).1)

theorem root_lower {δ : ℝ} (hd : 0 ≤ δ) (y : ℝ) : δ ≤ root δ y :=
  (Real.sqrt_sq hd).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (active_nonneg y)))

theorem root_increment (δ : ℝ) {y z : ℝ} (h : y ≤ z) :
    (root δ z - root δ y) * (root δ z + root δ y) ≤ z-y := by
  rw [mul_comm,← sq_sub_sq,root,root,Real.sq_sqrt (add_nonneg (sq_nonneg _) (active_nonneg _)),
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (active_nonneg _)),add_sub_add_left_eq_sub]
  exact (active_step h).2

/-- One-sided growth needs only the increasing root. -/
theorem forward_slope {δ y z : ℝ} (hd : 0 < δ) (h : y ≤ z) :
    shape δ z - shape δ y ≤ 1/(2*δ) * (z-y) := by
  have hm := sub_nonneg.mpr (root_mono δ h)
  have ha : shape δ z - shape δ y ≤ root δ z - root δ y := by
    calc
      _ ≤ (root δ z - root δ y)*cut z := by
        rw [shape,shape,sub_mul]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left (cut_step h).1 (Real.sqrt_nonneg _)) _
      _ ≤ _ := mul_le_of_le_one_right hm (cut_bin z).2
  refine ha.trans ?_
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),two_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add (root_lower hd.le z) (root_lower hd.le y)) hm).trans
    (root_increment δ h)

theorem reverse_slope (δ : ℝ) {y z : ℝ} (h : y ≤ z) :
    shape δ y - shape δ z ≤ 4 * Real.sqrt (δ^2+1/2) * (z-y) := by
  have hp := sub_nonneg.mpr h
  rcases le_total (1/2) y with e|e
  · rw [shape,shape,cut_stopped e,cut_stopped (e.trans h),mul_zero,mul_zero,sub_zero]
    positivity
  have hr : root δ y ≤ Real.sqrt (δ^2+1/2) := Real.sqrt_le_sqrt (add_le_add le_rfl
    ((min_le_right _ _).trans (max_le e (by norm_num))))
  calc
    _ ≤ root δ y * (cut y - cut z) := by
      rw [shape,shape,mul_sub]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right (root_mono δ h) (cut_bin z).1) _
    _ ≤ Real.sqrt (δ^2+1/2) * (4*(z-y)) :=
      mul_le_mul hr (cut_step h).2 (sub_nonneg.mpr (cut_step h).1) (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem shape_lip {δ : ℝ} (hd : 0 < δ) (y z : ℝ) :
    |shape δ y - shape δ z| ≤ gain δ * |y-z| := by
  wlog h : z ≤ y generalizing y z
  · rw [abs_sub_comm,abs_sub_comm y]
    exact this _ _ (le_of_not_ge h)
  have hp := sub_nonneg.mpr h
  rw [abs_of_nonneg hp,abs_sub_le_iff]
  exact ⟨(forward_slope hd h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp),
    (reverse_slope δ h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)⟩

end Slope

section Sharp
open Filter
open scoped Topology NNReal

def response (δ : ℝ) (x : X) (y : ℝ × ℝ) := law b U Q δ x y.1 y.2
def pointGain (δ : ℝ) (x : X) := 2 * |speed b U Q x| * gain δ

theorem gain_nonneg (δ : ℝ) : 0 ≤ gain δ := by
  unfold gain
  positivity

theorem law_bound {δ : ℝ} (hd : 0 < δ) (x : X) (u v : ℝ × ℝ) :
    dist (response b U Q δ x u) (response b U Q δ x v) ≤ pointGain b U Q δ x * dist u v := by
  let y := (u.1-u.2+1)/2
  let z := (v.1-v.2+1)/2
  have he : |y-z| ≤ dist u v := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    have hc := le_max_left |u.1 - v.1| |u.2 - v.2|
    have hh := le_max_right |u.1 - v.1| |u.2 - v.2|
    rw [abs_sub_le_iff] at hc hh ⊢
    unfold y z
    constructor <;> linarith only [hc,hh]
  rw [Real.dist_eq,response,response,law_shape,law_shape,←mul_sub,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),pointGain,mul_assoc (2*|speed b U Q x|) (gain δ)]
  exact mul_le_mul_of_nonneg_left
    ((shape_lip hd y z).trans (mul_le_mul_of_nonneg_left he (gain_nonneg δ))) (by positivity)

theorem law_lipschitz {δ : ℝ} (hd : 0 < δ) (x : X) :
    LipschitzWith (pointGain b U Q δ x).toNNReal (response b U Q δ x) := by
  apply LipschitzWith.of_dist_le_mul
  have g := gain_nonneg δ
  rw [Real.coe_toNNReal _ (show 0 ≤ pointGain b U Q δ x by unfold pointGain; positivity)]
  exact law_bound b U Q hd x

theorem uniform_gain (δ : ℝ) (x : X) :
    pointGain b U Q δ x ≤ gain δ / 2 := by
  apply le_trans (mul_le_mul_of_nonneg_right
    (show 2*|speed b U Q x| ≤ 1/2 by linarith [speed_bound b U Q x]) (gain_nonneg δ))
  exact le_of_eq (by ring)

theorem uniform_lipschitz {δ : ℝ} (hd : 0 < δ) (x : X) :
    LipschitzWith (gain δ / 2).toNNReal (response b U Q δ x) :=
  (law_lipschitz b U Q hd x).weaken (Real.toNNReal_mono (uniform_gain b U Q δ x))

theorem split_isometry (y z : ℝ) : dist (split y) (split z) = |y-z| := by
  rw [Prod.dist_eq,split,split,Real.dist_eq,Real.dist_eq]
  dsimp only
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,sub_sub_sub_cancel_left,abs_sub_comm z,
    max_self]

theorem split_bound {δ : ℝ} {x : X} {K : ℝ≥0}
    (hk : LipschitzWith K (response b U Q δ x)) (y z : ℝ) :
    2*|speed b U Q x| * |shape δ y-shape δ z| ≤ K * |y-z| := by
  have h := hk.dist_le_mul (split y) (split z)
  rw [split_isometry,Real.dist_eq,response,response,law_shape,law_shape,
    ← mul_sub,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have e (w : ℝ) : ((split w).1-(split w).2+1)/2 = w := by
    simp only [split]
    ring
  rwa [e,e] at h

theorem shape_interior (δ : ℝ) {y : ℝ} (h : 0 ≤ y) (hy : y ≤ 1) :
    shape δ y = Real.sqrt (δ^2+y) * cut y := by
  rw [shape,root,active,max_eq_left h,min_eq_right hy]

theorem onset_lower {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/4) {x : X} {K : ℝ≥0}
    (hk : LipschitzWith K (response b U Q δ x)) :
    2*|speed b U Q x| ≤ K * (2*δ) := by
  have hf : Tendsto (fun z : ℝ => (K:ℝ) * (2*δ+z)) (𝓝[>] 0) (𝓝 (K * (2*δ))) := by
    simpa only [add_zero] using
      (show Continuous (fun z : ℝ => (K:ℝ) * (2*δ+z)) by fun_prop).continuousWithinAt
        (x:=0) (s:=Set.Ioi 0) |>.tendsto
  apply ge_of_tendsto hf
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num)] with z hz
  let y := (2*δ+z)*z
  have h : 0 ≤ y := mul_nonneg (by linarith [hz.1]) hz.1.le
  have h' : y ≤ 1/4 := by
    unfold y
    nlinarith only [hd,hu,hz.1,hz.2]
  have s := split_bound b U Q hk y 0
  rw [shape_interior δ h (by linarith only [h']),cut_active h',mul_one,
    shape_interior δ le_rfl zero_le_one,cut_active (by norm_num),mul_one,add_zero,
    show δ^2+y = (δ+z)^2 by unfold y; ring, Real.sqrt_sq (add_nonneg hd hz.1.le),
    Real.sqrt_sq hd,add_sub_cancel_left,abs_of_pos hz.1,sub_zero,abs_of_nonneg h] at s
  apply le_of_mul_le_mul_right _ hz.1
  rw [mul_assoc (K:ℝ)]
  exact s

theorem cutoff_lower {δ : ℝ} {x : X} {K : ℝ≥0}
    (hk : LipschitzWith K (response b U Q δ x)) :
    2*|speed b U Q x| * (4*Real.sqrt (δ^2+1/2)) ≤ K := by
  have hf : Tendsto (fun z : ℝ => 2*|speed b U Q x| * (4 * Real.sqrt (δ^2+(1/2-z))))
      (𝓝[>] 0) (𝓝 (2*|speed b U Q x| * (4*Real.sqrt (δ^2+1/2)))) := by
    simpa only [sub_zero] using
      (show Continuous (fun z : ℝ => 2*|speed b U Q x| * (4 * Real.sqrt (δ^2+(1/2-z))))
        by fun_prop).continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto
  apply le_of_tendsto hf
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num)] with z hz
  let y := (1/2:ℝ) - z
  have h : 0 ≤ y := by unfold y; linarith [hz.2]
  have h' : y ≤ 1 := by unfold y; linarith [hz.1]
  have e : cut y = 4*z := by
    rw [cut,show 2-4*y=4*z by unfold y;ring,max_eq_right (by linarith [hz.1]),
      min_eq_right (by linarith [hz.2])]
  have s := split_bound b U Q hk y (1/2)
  rw [shape_interior δ h h',e,shape,cut_stopped le_rfl,mul_zero,sub_zero,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith [hz.1] : 0 ≤ 4*z)),
    show y-1/2 = -z by unfold y;ring,abs_neg,abs_of_pos hz.1] at s
  apply le_of_mul_le_mul_right _ hz.1
  exact le_trans (le_of_eq (by change 2*|speed b U Q x| * (4*Real.sqrt (δ^2+y))*z = _; ring)) s

theorem minimum_lipschitz {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/4) (x : X) (K : ℝ≥0) :
    LipschitzWith K (response b U Q δ x) ↔ pointGain b U Q δ x ≤ K := by
  constructor
  · intro hk
    rw [pointGain,gain,mul_max_of_nonneg _ _ (by positivity),max_le_iff]
    refine ⟨?_,cutoff_lower b U Q hk⟩
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact onset_lower b U Q hd.le hu hk
  intro h
  exact (law_lipschitz b U Q hd x).weaken (Real.toNNReal_le_iff_le_coe.mpr h)

theorem law_singular {x : X} (hs : speed b U Q x ≠ 0) (K : ℝ≥0) :
    ¬ LipschitzWith K (response b U Q 0 x) := by
  intro hk
  have e := onset_lower b U Q le_rfl (by norm_num) hk
  have h := abs_pos.mpr hs
  linarith only [h,e]

end Sharp

section Peak
open Filter
open scoped Topology NNReal

/-- A factorization locates the largest speed without numerical search. -/
theorem peak_polynomial (y : ℝ) (hy : 0 ≤ y) :
    16 * y ≤ 3 * Real.sqrt 3 * (1 + y^2)^2 := by
  have h : 3 * Real.sqrt 3 * (1 + y^2)^2 - 16 * y =
      (Real.sqrt 3*y-1)^2 * (Real.sqrt 3*y^2 + 2*y + 3*Real.sqrt 3) := by
    linear_combination
      (-Real.sqrt 3*y^4 - 3*Real.sqrt 3*y^2 + 6*y) *
        Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  rw [← sub_nonneg,h]
  positivity

theorem speed_sharp (x : X) : |speed b U Q x| ≤ 3 * Real.sqrt 3 / 32 := by
  obtain ⟨hl,hu⟩ := beta_bounds b U Q x
  have a := peak_polynomial |x 0| (abs_nonneg _)
  rw [sq_abs] at a
  have hs := abs_of_nonneg (sq_nonneg (1+(x 0)^2))
  rw [speed,abs_div,hs,abs_mul,abs_of_nonneg hl,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (abs_nonneg (x 0)),a]

def peak (U Q : ℝ) : X := ![Real.sqrt 3/3,U*(Real.sqrt 3/3)-Q,0,0]

theorem peak_label : label b U Q (peak U Q) = 0 := by
  funext i
  fin_cases i <;> simp [label,peak]

theorem peak_speed : speed b U Q (peak U Q) = 3 * Real.sqrt 3 / 32 := by
  have e : beta b U Q (peak U Q) = 1/4 := by simp [beta,peak_label,gate]
  rw [speed,e,show peak U Q 0 = Real.sqrt 3/3 by rfl,div_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem speed_reached {r : ℝ} : (∀ x, |speed b U Q x| ≤ r) ↔ 3 * Real.sqrt 3 / 32 ≤ r := by
  constructor
  · intro h
    exact (peak_speed b U Q).symm.le.trans
      ((le_abs_self _).trans (h (peak U Q)))
  exact fun h x => (speed_sharp b U Q x).trans h

def uniformGain (δ : ℝ) := (3 * Real.sqrt 3 / 16) * gain δ

theorem uniform_sharp {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/4) (K : ℝ≥0) :
    (∀ x, LipschitzWith K (response b U Q δ x)) ↔ uniformGain δ ≤ K := by
  have gp := gain_nonneg δ
  constructor
  · intro h
    have k := (minimum_lipschitz b U Q hd hu (peak U Q) K).mp (h _)
    rw [pointGain,peak_speed,abs_of_nonneg (by positivity : 0 ≤ 3 * Real.sqrt 3 / 32)] at k
    unfold uniformGain
    linarith only [k]
  intro h x
  apply (minimum_lipschitz b U Q hd hu x K).mpr
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_right
    (show 2 * |speed b U Q x| ≤ 3 * Real.sqrt 3 / 16 by linarith [speed_sharp b U Q x]) gp

theorem sharp_bound {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/4) (x : X) :
    LipschitzWith (uniformGain δ).toNNReal (response b U Q δ x) :=
  (uniform_sharp b U Q hd hu _).mpr (Real.le_coe_toNNReal _) x

theorem stopped_max {δ : ℝ} (hd : 0 ≤ δ) {r : ℝ} :
    (∀ x e, |law b U Q δ x e (e+1)| ≤ r) ↔ 3 * Real.sqrt 3 / 16 * δ ≤ r := by
  constructor
  · intro h
    have e := (le_abs_self _).trans (h (peak U Q) 1)
    rw [law_stopped b U Q hd,peak_speed] at e
    linarith only [e]
  intro h x e
  rw [law_stopped b U Q hd,abs_mul,abs_of_nonneg hd,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_right (show 2 * |speed b U Q x| ≤ 3 * Real.sqrt 3 / 16
    by linarith [speed_sharp b U Q x]) hd).trans h

end Peak

section Tube
open MeasureTheory Set

def tube := {x : X | x 0 ∈ Icc (0:ℝ) 1 ∧ ∀ i, |label b U Q x i| ≤ 1}

theorem tube_closed : IsClosed (tube b U Q) := by
  have e : tube b U Q = {x : X | x 0 ∈ Icc (0:ℝ) 1} ∩
      ⋂ i, {x : X | |label b U Q x i| ≤ 1} := by
    ext x
    simp [tube]
  rw [e]
  exact (isClosed_Icc.preimage (continuous_apply _)).inter
    (isClosed_iInter fun i => isClosed_le
      ((continuous_apply i).comp (label_c1 b U Q).continuous).abs continuous_const)

theorem tube_interior {x : X} (ht : x 0 ∈ Ioo (0:ℝ) 1)
    (hx : ∀ i, |label b U Q x i| < 1) : x ∈ interior (tube b U Q) := by
  let s := {z : X | z 0 ∈ Ioo (0:ℝ) 1} ∩ ⋂ i, {z : X | |label b U Q z i| < 1}
  have ho : IsOpen s := (isOpen_Ioo.preimage (continuous_apply _)).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt
      ((continuous_apply i).comp (label_c1 b U Q).continuous).abs continuous_const)
  refine interior_maximal (t := s) ?_ ho ⟨ht,mem_iInter.mpr hx⟩
  intro z hz
  exact ⟨Ioo_subset_Icc_self hz.1,fun i =>
    le_of_lt (show |label b U Q z i| < 1 from mem_iInter.mp hz.2 i)⟩

def inward (x : X) (s : ℝ) : X :=
  let y := label b U Q x
  let t := (1-s)*x 0+s/2
  ![t,(1-s)*y 0+(U+b*((1-s)*y 1))*t-Q,(1-s)*y 1,(1-s)*y 2]

theorem inward_zero (x : X) : inward b U Q x 0 = x := by
  funext i
  fin_cases i <;> simp [inward,label]
  ring

theorem inward_label (x : X) (s : ℝ) (i : Axis) :
    label b U Q (inward b U Q x s) i = (1-s)*label b U Q x i := by
  fin_cases i <;> simp [inward,label]
  ring

theorem tube_dense : tube b U Q ⊆ closure (interior (tube b U Q)) := by
  intro x hx
  have h : Continuous (inward b U Q x) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [inward] <;> fun_prop
  have hz : (0:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  have hm : inward b U Q x 0 ∈ closure (inward b U Q x '' Ioo (0:ℝ) 1) :=
    image_closure_subset_closure_image h (mem_image_of_mem _ hz)
  rw [inward_zero] at hm
  refine closure_mono ?_ hm
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨ht,hy⟩ := hx
  have hp := sub_pos.mpr hs.2
  apply tube_interior
  · change (1-s)*x 0+s/2 ∈ Ioo (0:ℝ) 1
    constructor
    · linarith only [mul_nonneg hp.le ht.1,hs.1]
    · linarith only [mul_le_mul_of_nonneg_left ht.2 hp.le,hs.1]
  intro i
  rw [inward_label,abs_mul,abs_of_pos hp]
  exact (mul_le_of_le_one_right hp.le (hy i)).trans_lt (by linarith only [hs.1])

theorem tube_ae {f : X → ℝ} (hf : Continuous f) (r : ℝ) :
    (∀ᵐ x ∂volume.restrict (tube b U Q), f x ≤ r) ↔ ∀ x ∈ tube b U Q, f x ≤ r := by
  constructor
  · intro h x hx
    have eq : (fun z => max (f z) r) =ᵐ[volume.restrict (tube b U Q)] (fun _ => r) := by
      filter_upwards [h] with z hz using max_eq_right hz
    have ht := Measure.eqOn_of_ae_eq (μ:=volume) eq
      (hf.max continuous_const).continuousOn continuousOn_const (tube_dense b U Q) hx
    exact max_eq_right_iff.mp ht
  intro h
  filter_upwards [ae_restrict_mem (tube_closed b U Q).measurableSet] with z hz using h z hz

theorem tube_volume {f : X → ℝ} {x : X} (hf : Continuous f) (hx : x ∈ tube b U Q)
    {r : ℝ} (h : r < f x) : 0 < volume {z ∈ tube b U Q | r < f z} := by
  have e : IsOpen {z | r < f z} := isOpen_lt continuous_const hf
  have hn := mem_closure_iff.mp (tube_dense b U Q hx) _ e h
  exact ((e.inter isOpen_interior).measure_pos volume hn).trans_le
    (measure_mono fun z hz => ⟨interior_subset hz.2,hz.1⟩)

def terminal (U Q : ℝ) : X := ![1,U-Q,0,0]

theorem terminal_mem : terminal U Q ∈ tube b U Q := by
  refine ⟨right_mem_Icc.mpr zero_le_one, fun i => ?_⟩
  rw [label_center b U Q (x:=terminal U Q) rfl rfl rfl rfl]
  simp

theorem peak_mem : peak U Q ∈ tube b U Q := by
  refine ⟨?_, fun i => ?_⟩
  · change Real.sqrt 3 / 3 ∈ Icc (0:ℝ) 1
    have hr : Real.sqrt 3 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    exact ⟨by positivity, by linarith only [hr]⟩
  rw [peak_label]
  simp

end Tube

section Optimal
open MeasureTheory Set
open scoped NNReal

theorem amp_tube {x : X} (hx : x ∈ tube b U Q) : amp b U Q x ≤ 1/8 := by
  have hsq : (x 0)^2 ≤ 1 := by nlinarith only [hx.1.1,hx.1.2]
  rw [amp,div_le_iff₀ (by positivity)]
  linarith only [hsq,mul_le_mul_of_nonneg_right (beta_bounds b U Q x).2 (sq_nonneg (x 0))]

theorem path_tube {δ : ℝ} (hd : 0 ≤ δ) {x : X} (hx : x ∈ tube b U Q) :
    path b U Q δ x ≤ 1/64 + δ/4 := by
  have h := amp_tube b U Q hx
  have sq := pow_le_pow_left₀ (amp_bounds b U Q x).1 h 2
  rw [path]
  linarith only [sq,mul_le_mul_of_nonneg_left h hd]

theorem power_tube {x : X} (hx : x ∈ tube b U Q) : power b U Q 0 x ≤ 1/32 := by
  have h : 0 ≤ x 0 := hx.1.1
  have e : x 0/(1+(x 0)^2) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [sq_nonneg (x 0-1)])
  have ha := pow_le_pow_left₀ (show 0 ≤ x 0/(1+(x 0)^2) by positivity) e 3
  have hb := pow_le_pow_left₀ (beta_bounds b U Q x).1 (beta_bounds b U Q x).2 2
  have he : power b U Q 0 x = 4*(beta b U Q x)^2*(x 0/(1+(x 0)^2))^3 := by
    simp only [power,speed,amp,zero_add]
    field_simp
    ring
  rw [he]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4))
    ha (by positivity) (by norm_num)).trans (by norm_num)

theorem path_max_ae {δ : ℝ} (hd : 0 ≤ δ) (r : ℝ) :
    (∀ᵐ x ∂volume.restrict (tube b U Q), path b U Q δ x ≤ r) ↔ 1/64 + δ/4 ≤ r := by
  rw [tube_ae b U Q (path_c1 b U Q δ).continuous]
  constructor
  · intro h
    exact (path_center b U Q δ (x:=terminal U Q) rfl rfl rfl rfl).symm.le.trans
      (h _ (terminal_mem b U Q))
  exact fun h _ hx => (path_tube b U Q hd hx).trans h

theorem power_max_ae (r : ℝ) :
    (∀ᵐ x ∂volume.restrict (tube b U Q), power b U Q 0 x ≤ r) ↔ 1/32 ≤ r := by
  rw [tube_ae b U Q (power_c1 b U Q 0).continuous]
  constructor
  · intro h
    have e := power_center b U Q 0 (x:=terminal U Q) rfl rfl rfl rfl
    rw [zero_div,add_zero] at e
    exact e.symm.le.trans (h _ (terminal_mem b U Q))
  exact fun h _ hx => (power_tube b U Q hx).trans h

theorem stopped_max_ae {δ : ℝ} (hd : 0 ≤ δ) (r : ℝ) :
    (∀ᵐ x ∂volume.restrict (tube b U Q), ∀ e, |law b U Q δ x e (e+1)| ≤ r) ↔
      3 * Real.sqrt 3 / 16 * δ ≤ r := by
  constructor
  · intro h
    have h' : ∀ᵐ x ∂volume.restrict (tube b U Q), 2 * speed b U Q x * δ ≤ r := by
      filter_upwards [h] with x hx
      rw [← law_stopped b U Q hd x 1]
      exact (le_abs_self _).trans (hx 1)
    have e := (tube_ae b U Q
      ((continuous_const.mul (speed_c1 b U Q).continuous).mul continuous_const) r).mp h'
      _ (peak_mem b U Q)
    rw [peak_speed] at e
    linarith only [e]
  intro h
  exact Filter.Eventually.of_forall ((stopped_max b U Q hd).mpr h)

theorem tube_gain_ae {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/4) (K : ℝ≥0) :
    (∀ᵐ x ∂volume.restrict (tube b U Q), LipschitzWith K (response b U Q δ x)) ↔
      uniformGain δ ≤ K := by
  constructor
  · intro h
    have h' : ∀ᵐ x ∂volume.restrict (tube b U Q), pointGain b U Q δ x ≤ K := by
      filter_upwards [h] with x hx using (minimum_lipschitz b U Q hd hu x K).mp hx
    have hc : Continuous (pointGain b U Q δ) :=
      (continuous_const.mul (speed_c1 b U Q).continuous.abs).mul continuous_const
    have e := (tube_ae b U Q hc K).mp h' _ (peak_mem b U Q)
    rw [pointGain,peak_speed,abs_of_nonneg (by positivity : 0 ≤ 3 * Real.sqrt 3 / 32)] at e
    unfold uniformGain
    linarith only [e]
  intro h
  exact Filter.Eventually.of_forall ((uniform_sharp b U Q hd hu K).mpr h)

end Optimal

end Kasumi.Trigger
#print axioms Kasumi.Trigger.label_c1
#print axioms Kasumi.Trigger.gate_c1
#print axioms Kasumi.Trigger.beta_c1
#print axioms Kasumi.Trigger.amp_c1
#print axioms Kasumi.Trigger.speed_c1
#print axioms Kasumi.Trigger.path_c1
#print axioms Kasumi.Trigger.power_c1
#print axioms Kasumi.Trigger.law_continuous
#print axioms Kasumi.Trigger.label_along
#print axioms Kasumi.Trigger.beta_along
#print axioms Kasumi.Trigger.amp_along
#print axioms Kasumi.Trigger.amp_rate
#print axioms Kasumi.Trigger.path_along
#print axioms Kasumi.Trigger.path_rate
#print axioms Kasumi.Trigger.gate_bounds
#print axioms Kasumi.Trigger.beta_bounds
#print axioms Kasumi.Trigger.amp_bounds
#print axioms Kasumi.Trigger.speed_bound
#print axioms Kasumi.Trigger.speed_nonneg
#print axioms Kasumi.Trigger.path_nonneg
#print axioms Kasumi.Trigger.path_le
#print axioms Kasumi.Trigger.path_bounds
#print axioms Kasumi.Trigger.power_bound
#print axioms Kasumi.Trigger.gate_wall
#print axioms Kasumi.Trigger.beta_wall
#print axioms Kasumi.Trigger.amp_trace
#print axioms Kasumi.Trigger.speed_trace
#print axioms Kasumi.Trigger.path_trace
#print axioms Kasumi.Trigger.power_trace
#print axioms Kasumi.Trigger.law_trace
#print axioms Kasumi.Trigger.label_center
#print axioms Kasumi.Trigger.beta_center
#print axioms Kasumi.Trigger.amp_center
#print axioms Kasumi.Trigger.speed_center
#print axioms Kasumi.Trigger.path_center
#print axioms Kasumi.Trigger.power_center
#print axioms Kasumi.Trigger.law_active
#print axioms Kasumi.Trigger.law_stopped
#print axioms Kasumi.Trigger.stopped_bound
#print axioms Kasumi.Trigger.pair_positive
#print axioms Kasumi.Trigger.law_nonneg
#print axioms Kasumi.Trigger.law_ordered
#print axioms Kasumi.Trigger.entropy_production
#print axioms Kasumi.Trigger.law_shape
#print axioms Kasumi.Trigger.active_nonneg
#print axioms Kasumi.Trigger.active_step
#print axioms Kasumi.Trigger.cut_bin
#print axioms Kasumi.Trigger.cut_active
#print axioms Kasumi.Trigger.cut_stopped
#print axioms Kasumi.Trigger.cut_step
#print axioms Kasumi.Trigger.root_mono
#print axioms Kasumi.Trigger.root_lower
#print axioms Kasumi.Trigger.root_increment
#print axioms Kasumi.Trigger.forward_slope
#print axioms Kasumi.Trigger.reverse_slope
#print axioms Kasumi.Trigger.shape_lip
#print axioms Kasumi.Trigger.gain_nonneg
#print axioms Kasumi.Trigger.law_bound
#print axioms Kasumi.Trigger.law_lipschitz
#print axioms Kasumi.Trigger.uniform_gain
#print axioms Kasumi.Trigger.uniform_lipschitz
#print axioms Kasumi.Trigger.split_isometry
#print axioms Kasumi.Trigger.split_bound
#print axioms Kasumi.Trigger.shape_interior
#print axioms Kasumi.Trigger.onset_lower
#print axioms Kasumi.Trigger.cutoff_lower
#print axioms Kasumi.Trigger.minimum_lipschitz
#print axioms Kasumi.Trigger.law_singular
#print axioms Kasumi.Trigger.peak_polynomial
#print axioms Kasumi.Trigger.speed_sharp
#print axioms Kasumi.Trigger.peak_label
#print axioms Kasumi.Trigger.peak_speed
#print axioms Kasumi.Trigger.speed_reached
#print axioms Kasumi.Trigger.uniform_sharp
#print axioms Kasumi.Trigger.sharp_bound
#print axioms Kasumi.Trigger.stopped_max
#print axioms Kasumi.Trigger.tube_closed
#print axioms Kasumi.Trigger.tube_interior
#print axioms Kasumi.Trigger.inward_zero
#print axioms Kasumi.Trigger.inward_label
#print axioms Kasumi.Trigger.tube_dense
#print axioms Kasumi.Trigger.tube_ae
#print axioms Kasumi.Trigger.tube_volume
#print axioms Kasumi.Trigger.terminal_mem
#print axioms Kasumi.Trigger.peak_mem
#print axioms Kasumi.Trigger.amp_tube
#print axioms Kasumi.Trigger.path_tube
#print axioms Kasumi.Trigger.power_tube
#print axioms Kasumi.Trigger.path_max_ae
#print axioms Kasumi.Trigger.power_max_ae
#print axioms Kasumi.Trigger.stopped_max_ae
#print axioms Kasumi.Trigger.tube_gain_ae
