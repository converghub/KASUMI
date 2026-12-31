import wave_align
import wave_fields

/-! WP 53. A finite rational search with one target for the whole moving state and the eight tested thermal channels. Exact and noisy data are distinguished. The field target uses the specified positive feedback law. -/
noncomputable section

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

theorem area_abs (s u : ℝ) : |area s-area u| ≤ |u-s|/2 := by
  rcases le_total s u with h | h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (area_mono h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact area_distance h
  rw [abs_of_nonneg (sub_nonneg.mpr (area_mono h)),abs_sub_comm u,
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact area_distance h

theorem clipped_abs (R s u : ℝ) : |clipped R s-clipped R u| ≤ |u-s| := by
  rcases le_total s u with h | h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (clipped_mono R h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact clipped_dist R h
  rw [abs_of_nonneg (sub_nonneg.mpr (clipped_mono R h)),abs_sub_comm u,
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact clipped_dist R h

theorem integrated_rate (M R : ℝ) (hc : 1 < c) (hr : 0 ≤ r) :
    total M c r R ≤ r/2*R^2*(2*R)^2 := by
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (sharp_reach area_mono area_continuous M hc hr).2
  rintro _ ⟨x,hx,rfl⟩
  refine (area_abs _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact div_le_div_of_nonneg_right (by simpa [Real.dist_eq] using mem_closedBall.mp hx.2)
    (by norm_num)

theorem all_slices_rate (M : ℝ) (hR : 0 ≤ R) (hc : 1 < c) (hr : 0 ≤ r) :
    instant M c r R ≤ r*R*(2*R)^2 := by
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (section_iff hR hc hr M _).mp
  intro t ht x hx
  refine (clipped_abs _ _ _).trans ?_
  rw [← sub_mul,sub_sub_sub_cancel_left,abs_mul,abs_sub_comm,abs_of_nonneg ht.1]
  exact mul_le_mul (by simpa [Real.dist_eq] using mem_closedBall.mp hx.2) ht.2 ht.1 hr

def price {K : Type*} [Field K] (n : ℕ) (L J R : K) :=
  (L+J)^n * ((R+1)*((2*R)^3+R*(2*R)^2))

theorem composed_bound {n : ℕ} (hn : 0 < n) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hr : 0 ≤ r) (hr' : r ≤ 1) {V D V₀ D₀ : ℝ} (hv : 0 ≤ V) (hd : 0 ≤ D)
    (hv' : V ≤ V₀) (hd' : D ≤ r*D₀) :
    allowance n (L*r) J V D ≤ r*((L+J)^n*(V₀+D₀)) := by
  have hl : (L*r)^n ≤ r*(L+J)^n := by
    rw [mul_pow,mul_comm (L^n)]
    have g := pow_le_pow_of_le_one hr hr' hn
    rw [pow_one] at g
    exact mul_le_mul g (pow_le_pow_left₀ hL (le_add_of_nonneg_right hJ) _) (by positivity) hr
  have ht : (L*r+J)^n-(L*r)^n ≤ (L+J)^n :=
    (sub_le_self _ (by positivity)).trans
      (pow_le_pow_left₀ (by positivity) (add_le_add
        (mul_le_of_le_one_right hL hr') le_rfl) _)
  refine (add_le_add ((mul_le_mul_of_nonneg_right hl hv).trans
    (mul_le_mul_of_nonneg_left hv' (by positivity)))
    ((mul_le_mul_of_nonneg_right ht hd).trans
    (mul_le_mul_of_nonneg_left hd' (by positivity)))).trans_eq ?_
  ring

theorem contract_price (M : ℝ) (hR : 0 ≤ R) (hc : 1 < c) (hr : 0 ≤ r)
    (hr' : r ≤ 1) (hL : 0 ≤ L) (hJ : 0 ≤ J) {n : ℕ} (hn : 0 < n) :
    whole n M c r L J R ≤ r*price n L J R ∧ eachSlice n M c r L J R ≤ r*price n L J R := by
  unfold whole eachSlice price
  rw [mul_add (R+1)]
  constructor
  · apply composed_bound hn hL hJ hr hr' (by positivity) (total_nonnegative M R hc hr)
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    refine (integrated_rate M R hc hr).trans ?_
    have : 0 ≤ r*(R/2+1)*R*(2*R)^2 := by positivity
    linarith
  apply composed_bound hn hL hJ hr hr' (by positivity) (instant_nonnegative M hc hr hR)
  · exact le_mul_of_one_le_left (by positivity) (by linarith)
  refine (all_slices_rate M hR hc hr).trans ?_
  have : 0 ≤ r*R^2*(2*R)^2 := by positivity
  linarith

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

theorem cost_mono {n : ℕ} {K : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hJ : 0 ≤ J) (hj : J ≤ K) :
    price n L J R ≤ price n L K R :=
  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg hL hJ)
    (add_le_add le_rfl hj) _) (by positivity)

/-- Choosing a strength accuracy first avoids paying for both types of
amplification in the same product. -/
def limit (n : ℕ) (L J R τ : ℚ) :=
  min 1 (min (τ/(1+L)) (τ^n/(1+price n L J R)))

theorem cast_price (n : ℕ) (L J R : ℚ) :
    ((price n L J R : ℚ) : ℝ) = price n (L:ℝ) J R := by
  simp [price]

theorem limit_pos {τ L J R : ℚ} (n : ℕ) (ht : 0 < τ)
    (hl : 0 ≤ L) (hj : 0 ≤ J) (hv : 0 ≤ R) :
    0 < limit n L J R τ := by
  unfold limit price
  positivity

theorem limit_le {τ L J R v : ℚ} {n : ℕ} (hl : 0 ≤ L) (hj : 0 ≤ J)
    (hv : 0 ≤ R) (h : v ≤ limit n L J R τ) :
    v ≤ 1 ∧ v*(1+L) ≤ τ ∧ v*(1+price n L J R) ≤ τ^n := by
  have hp : 0 ≤ price n L J R := by unfold price; positivity
  have i := le_min_iff.mp h
  have j := le_min_iff.mp i.2
  exact ⟨i.1,(le_div_iff₀ (by positivity)).mp j.1,(le_div_iff₀ (by positivity)).mp j.2⟩

theorem control_cost {τ L J R r : ℚ} {n : ℕ} (hn : 0 < n) (hl : 0 ≤ L) (hj : 0 ≤ J)
    (hv : 0 ≤ R) (hr : 0 ≤ r) (h : r ≤ limit n L J R τ)
    {K : ℝ} (hk : 0 ≤ K) (hb : K ≤ J) (hc : 1 < c) (M : ℝ) :
    (L:ℝ)*r ≤ τ ∧ whole n M c r L K R ≤ (τ:ℝ)^n ∧ eachSlice n M c r L K R ≤ (τ:ℝ)^n := by
  obtain ⟨h₀,h₁,h₂⟩ := limit_le hl hj hv h
  have hL : (0:ℝ) ≤ L := by exact_mod_cast hl
  have hR : (0:ℝ) ≤ R := by exact_mod_cast hv
  have h₃ : (0:ℝ) ≤ r := by exact_mod_cast hr
  have h₄ : (r:ℝ) ≤ 1 := by exact_mod_cast h₀
  have w := contract_price M hR hc h₃ h₄ hL hk hn
  have g : (L:ℝ)*r ≤ τ := by
    exact_mod_cast (show L*r ≤ τ by linarith)
  have z : (r:ℝ)*price n (L:ℝ) K R ≤ (τ:ℝ)^n := by
    refine (mul_le_mul_of_nonneg_left (cost_mono hR hL hk hb) h₃).trans ?_
    rw [← cast_price]
    exact_mod_cast (show r*price n L J R ≤ τ^n by linarith)
  exact ⟨g,w.1.trans z,w.2.trans z⟩

def Meets {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ι : Ω → X)
    (n : ℕ) (M c r τ : ℝ) (p q : Active.Mixed) :=
  (∀ᵐ y ∂μ, Outside M c r (ι y) → dist (eulerian p (ι y)) (eulerian q (ι y)) ≤ τ) ∧
  moment μ n (eulerian p ∘ ι) (eulerian q ∘ ι) ≤ ENNReal.ofReal (τ^n) ∧
  MemLp (eulerian p ∘ ι-eulerian q ∘ ι) n μ ∧
  eLpNorm (eulerian p ∘ ι-eulerian q ∘ ι) n μ ≤ ENNReal.ofReal τ

theorem meets {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Ω → X}
    {V D τ : ℝ} {n : ℕ} (hn : 0 < n) (ht : 0 ≤ τ)
    (h : Quality μ ι M c r L J V D p q) (hl : L*r ≤ τ)
    (he : allowance n (L*r) J V D ≤ τ^n) :
    Meets μ ι n M c r τ p q := by
  have v := h.2 n hn
  have hi := ENNReal.ofReal_le_ofReal he
  refine ⟨?_,v.1.trans hi,v.2.1,v.2.2.trans ?_⟩
  · filter_upwards [h.1] with x hx using fun g => (hx g).trans hl
  have h₁ : (0:ℝ) < n := by exact_mod_cast hn
  refine (ENNReal.rpow_le_rpow hi (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_pow ht,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    one_div,mul_inv_cancel₀ h₁.ne',ENNReal.rpow_one]

def AccuracyGoal (W : Set X) (n : ℕ) (M c r τ : ℝ) (p q : Active.Mixed) :=
  Meets (volume.restrict W) id n M c r τ p q ∧ ∀ t,
    Meets (volume.restrict (slice t ⁻¹' W)) (slice t) n M c r τ p q

theorem deliver {L K J R τ r : ℚ} {n : ℕ} (hn : 0 < n) (ht : 0 < τ)
    (hl : 0 ≤ L) (hk : 0 ≤ K) (hj : K ≤ J) (hv : 0 ≤ R) (hr : 0 ≤ r)
    (h : r ≤ limit n L J R τ) (hc : 1 < c) (s : Score M c r R L K W p q) :
    AccuracyGoal W n M c r τ p q := by
  have a := control_cost hn hl (hk.trans hj) hv hr h (Rat.cast_nonneg.mpr hk) (Rat.cast_le.mpr hj) hc M
  have hu : (0:ℝ) ≤ τ := by exact_mod_cast ht.le
  exact ⟨meets hn hu s.integrated a.1 a.2.1,fun t => meets hn hu (s.each t) a.1 a.2.2⟩

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {S B D R A k d τ ε : ℚ} {φ : Scalar} {δ : ℝ} {n : ℕ}

/-- Independent enclosures for the field window and the tested heat budget. -/
structure Settings (B D R A : ℚ) (M Y Z b a : ℝ) (φ : Scalar) (W : Set X) : Prop where
  lab : 0 ≤ M
  left : 0 ≤ b
  right : 0 ≤ a
  size : 0 ≤ R
  phase : (|Z|+|Y|)*R ≤ A
  compact : IsCompact W
  forward : ∀ p ∈ W, 0 ≤ p 0
  window : W ⊆ closedBall (0:X) R
  test : Heating.Envelope φ B D
  support : tsupport φ ⊆ closedBall (0:X) R

structure Scale (R S : ℚ) (M b a : ℝ) : Prop where
  domain : R ≤ S
  lab : |M| ≤ S
  left : b ≤ S
  right : a ≤ S

def modulus (S A : ℚ) := Bound.gain S A (Bound.roundedExp A)

def coarse (S A : ℚ) := Bound.jump S A (Bound.roundedExp A)

def jump (S A c : ℚ) := Bound.refinedJump S A (Bound.roundedExp A) (c-1)

theorem modulus_positive (S A : ℚ) : 0 ≤ modulus S A :=
  Rat.cast_nonneg.mp (Bound.gain_nonneg _ _ _)

theorem jump_bounds (S A c : ℚ) : 0 ≤ jump S A c ∧ jump S A c ≤ coarse S A := by
  exact ⟨le_min (Rat.cast_nonneg.mp (Bound.jump_nonneg _ _ _)) (le_max_left _ _),
    Bound.refined_le _ _ _ _⟩

structure Result (B D R A S c r : ℚ) (M Y Z b a x δ : ℝ) (φ : Scalar) (W : Set X)
    (p : Active.Mixed) (j : ℕ) : Prop where
  estimate : |x-c| ≤ r
  law : Heating.Report φ B D ((c:ℝ)+r) A R r p (field M Y Z b a c)
  heat : ∀ (e f : Readouts) (i : Fin 8) (v η : ℝ),
    |(field M Y Z b a c).eight φ f i - v| ≤ η → |p.eight φ e i - v| ≤
      ((Heating.rationalGain B D R A (c+r) j i * r : ℚ) : ℝ) +
        |Heating.reading e i - Heating.reading f i| + η
  state : δ = 1/8 → Score M c r R (modulus S A) (jump S A c) W p (field M Y Z b a c)

namespace Settings

variable (g : Settings B D R A M Y Z b a φ W)
include g

theorem combined {c r : ℚ} (s : Scale R S M b a) (hc : 1 < c) (hu : c+r ≤ S)
    (he : |x-c| ≤ r) (hx : 1 < x) (hp : Onset.Closed (wave x) M Y Z b a δ p) (j : ℕ) :
    Result B D R A S c r M Y Z b a x δ φ W p j := by
  have hv : (0:ℝ) ≤ R := by exact_mod_cast g.size
  have hv' : (1:ℝ) < c := by exact_mod_cast hc
  have hr := (abs_nonneg _).trans he
  have hi := (abs_le.mp he).2
  have hl : (1:ℚ) ≤ c+r := le_trans hc.le (le_add_of_nonneg_right (Rat.cast_nonneg.mp hr))
  have law := Heating.report M Y Z g.left g.right g.test
    (Heating.support_box Y Z hv g.support g.phase) hx hv' (by linarith : x ≤ (c:ℝ)+r)
    (le_add_of_nonneg_right hr) he hp (canonical M Y Z g.left g.right hv').2
  refine ⟨he,law,?_,?_⟩
  · intro e f i v η hv
    have h := Heating.rational_bound g.size hl g.test g.support g.phase j i
    rw [Rat.cast_add] at h
    rw [Rat.cast_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add ((law.all_terms e f i).trans
      (add_le_add (mul_le_mul_of_nonneg_right h hr) le_rfl)) hv)
  intro h
  subst δ
  exact rated g.compact g.forward g.left g.right g.size g.window g.phase
    s.domain s.lab s.left s.right hc hu he ⟨hx,hp⟩

theorem residual {c : ℚ} (s : Scale R S M b a) (hk : 0 ≤ k) (hc : 1 < c)
    (hu : c+Heating.residualRadius k d ε c ≤ S) (hx : 1 < x)
    (hp : Onset.Closed (wave x) M Y Z b a δ p) (hz : |signal k p-d| ≤ ε) (j : ℕ) :
    Result B D R A S c (Heating.residualRadius k d ε c) M Y Z b a x δ φ W p j := by
  have hv : (0:ℝ) ≤ R := by exact_mod_cast g.size
  have hv' : (1:ℝ) < c := by exact_mod_cast hc
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
  have i := Heating.residual_report M Y Z g.left g.right g.lab g.test
    (Heating.support_box Y Z hv g.support g.phase) hk' hx hv' hp hz
  exact g.combined s hc hu (by rw [Heating.residual_cast]; exact i.1) hx hp j

end Settings

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {S B D R A k d τ ε : ℚ} {φ : Scalar} {δ : ℝ} {n : ℕ}

/-- One finite bisection count serves both state and heat targets. -/
def amount (n j : ℕ) (B D R A S d τ : ℚ) :=
  min τ (limit n (modulus S A) (coarse S A) R τ * Heating.amplification B D R A d j)

def accuracy (n j : ℕ) (B D R A S d τ : ℚ) :=
  Heating.tolerance B D R A d (amount n j B D R A S d τ) j

def center (n j : ℕ) (B D R A S k d τ : ℚ) := runCenter k d (accuracy n j B D R A S d τ)

def radius (n j : ℕ) (B D R A S k d τ : ℚ) := runRadius k d (accuracy n j B D R A S d τ)

theorem amount_pos (n j : ℕ) (B D A S d : ℚ) (hR : 0 ≤ R) (ht : 0 < τ) :
    0 < amount n j B D R A S d τ := by
  have hg := jump_bounds S A 0
  exact lt_min ht (mul_pos (limit_pos n ht (modulus_positive S A) (hg.1.trans hg.2) hR)
    (Heating.amplification_pos _ _ _ _ _ _))

theorem amount_le (n j : ℕ) (B D R A S d τ : ℚ) :
    accuracy n j B D R A S d τ ≤ limit n (modulus S A) (coarse S A) R τ :=
  (div_le_iff₀ (Heating.amplification_pos _ _ _ _ _ _)).mpr (min_le_right _ _)

theorem run_strength {η : ℚ} (hk : 0 ≤ k) (hd : 1/2 < d) (he : 0 < η) :
    |recover k d - (runCenter k d η:ℝ)| < runRadius k d η := by
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (0:ℝ) ≤ d := by exact_mod_cast (by linarith : (0:ℚ) ≤ d)
  have h₁ : 1 ≤ upper k (1+(d:ℝ)) := (show 1 ≤ lower 1 by norm_num [lower]).trans
    (slope_order hk' (le_add_of_nonneg_right hd'))
  exact (le_mul_of_one_le_left (abs_nonneg _) h₁).trans_lt (run_error hk hd he)

theorem allocated (n j : ℕ) (B D A S : ℚ) (hk : 0 ≤ k) (hd : 1/2 < d)
    (hR : 0 ≤ R) (hS : 2+d ≤ S) (ht : 0 < τ) :
    let c := center n j B D R A S k d τ
    let r := radius n j B D R A S k d τ
    1 < c ∧ c+r ≤ S ∧ 0 < r ∧ r ≤ limit n (modulus S A) (coarse S A) R τ ∧
      |recover k d - (c:ℝ)| < r := by
  intro c r
  have ht' := amount_pos n j B D A S d hR ht
  have g := Heating.tolerance_pos B D R A d j ht'
  have i := run_radius hk hd g
  have x : 0 < r := i.1
  have y : r ≤ limit n (modulus S A) (coarse S A) R τ :=
    i.2.1.trans (amount_le n j B D R A S d τ)
  have z : r ≤ 1 := y.trans (min_le_left _ _)
  have e : (c:ℝ) ∈ Ioc 1 (1+(d:ℝ)) := Heating.solve_inside B D R A j hk hd ht'
  have e' : 1 < c := by exact_mod_cast e.1
  have eu : c ≤ 1+d := by exact_mod_cast e.2
  exact ⟨e',by linarith,x,y,run_strength hk hd g⟩

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {S B D R A k d τ ε : ℚ} {φ : Scalar} {δ : ℝ} {n : ℕ}

def ThermalGoal (φ : Scalar) (τ x c : ℝ) (p q : Active.Mixed) :=
  ∀ e, |x-c| + ∑ i, |p.eight φ e i - q.eight φ e i| < τ

namespace Settings

variable (g : Settings B D R A M Y Z b a φ W) (s : Scale R S M b a)

include g s

theorem prescribed (hS : 2+d ≤ S) (hn : 0 < n) (j : ℕ) (hk : 0 ≤ k)
    (hd : 1/2 < d) (ht : 0 < τ) (hx : 1 < x)
    (hp : Onset.Closed (wave x) M Y Z b a δ p) (hs : signal k p = d) :
    let c := center n j B D R A S k d τ
    let r := radius n j B D R A S k d τ
    let q := field M Y Z b a c
    Result B D R A S c r M Y Z b a x δ φ W p j ∧
    ThermalGoal φ τ x c p q ∧
    (δ = 1/8 → AccuracyGoal W n M c r τ p q) := by
  intro c r q
  obtain ⟨hc,hu,hr,hl,hz⟩ := allocated n j B D A S hk hd g.size hS ht
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (1:ℝ)/2 < d := by simpa using (Rat.cast_lt (K := ℝ)).mpr hd
  obtain ⟨hv,hu'⟩ := recover_spec hk' hd'
  have h : x = recover k d := by
    have u := Heating.closed_signal M Y Z g.left g.right g.lab hx hp k
    exact (strict hk').injOn hx.le hv.le ((u.symm.trans hs).trans hu'.symm)
  have hy : |x-c| ≤ r := h.symm ▸ hz.le
  have result := g.combined s hc hu hy hx hp j
  refine ⟨result,?_,?_⟩
  · intro e
    have H := Heating.solve_spec g.left g.right g.lab g.test g.size g.support g.phase hk hd
      (amount_pos n j B D A S d g.size ht) hx hp hs j e
    exact H.2.2.2.trans_le (Rat.cast_le.mpr (min_le_left _ _))
  intro i
  have k := jump_bounds S A c
  have hc' : (1:ℝ) < c := by exact_mod_cast hc
  exact deliver hn ht (modulus_positive S A) k.1 k.2 g.size hr.le hl hc' (result.state i)

/-- The same rational center is used for every component, every time and all eight channels. -/
theorem finite (hS : 2+d ≤ S) (hn : 0 < n) (j : ℕ) (hk : 0 ≤ k)
    (hd : 1/2 < d) (ht : 0 < τ) :
    let c := center n j B D R A S k d τ
    let r := radius n j B D R A S k d τ
    let q := field M Y Z b a c
    Observed M Y Z b a k d (recover k d) (field M Y Z b a (recover k d)) ∧
    Family M Y Z b a c q ∧
    0 < r ∧ 1 < c-r ∧
    ∀ x p, Observed M Y Z b a k d x p →
      x = recover k d ∧ Onset.SameFuture (field M Y Z b a (recover k d)) p ∧
      Result B D R A S c r M Y Z b a x (1/8) φ W p j ∧
      ThermalGoal φ τ x c p q ∧ AccuracyGoal W n M c r τ p q := by
  intro c r q
  have h := amount_pos n j B D A S d g.size ht
  have w := run_spec hk hd (Heating.tolerance_pos B D R A d j h)
  have hl : (1:ℝ) < (c:ℝ)-r := w.openEnd
  have hc : 1 < (c:ℝ) := hl.trans_le (sub_le_self _ w.radius)
  have hr : 0 < r := (allocated n j B D A S hk hd g.size hS ht).2.2.1
  have i := (validated M Y Z g.left g.right g.lab w).2.2
  refine ⟨i,canonical M Y Z g.left g.right hc,hr,by exact_mod_cast hl,?_⟩
  intro x p hp
  have z := g.prescribed s hS hn j hk hd ht hp.1.1 hp.1.2 hp.2
  have e := ((observed_iff M Y Z g.left g.right g.lab w.weight).mp hp).2.1
  subst x
  exact ⟨rfl,complete_family M Y Z g.left g.right i.1 hp.1,z.1,z.2.1,z.2.2 rfl⟩

end Settings

end Kasumi.Drive.Wave

end

#print axioms Kasumi.Drive.Wave.area_abs
#print axioms Kasumi.Drive.Wave.clipped_abs
#print axioms Kasumi.Drive.Wave.integrated_rate
#print axioms Kasumi.Drive.Wave.all_slices_rate
#print axioms Kasumi.Drive.Wave.composed_bound
#print axioms Kasumi.Drive.Wave.contract_price
#print axioms Kasumi.Drive.Wave.cost_mono
#print axioms Kasumi.Drive.Wave.cast_price
#print axioms Kasumi.Drive.Wave.limit_pos
#print axioms Kasumi.Drive.Wave.limit_le
#print axioms Kasumi.Drive.Wave.control_cost
#print axioms Kasumi.Drive.Wave.meets
#print axioms Kasumi.Drive.Wave.deliver
#print axioms Kasumi.Drive.Wave.modulus_positive
#print axioms Kasumi.Drive.Wave.jump_bounds
#print axioms Kasumi.Drive.Wave.Settings.combined
#print axioms Kasumi.Drive.Wave.Settings.residual
#print axioms Kasumi.Drive.Wave.amount_pos
#print axioms Kasumi.Drive.Wave.amount_le
#print axioms Kasumi.Drive.Wave.run_strength
#print axioms Kasumi.Drive.Wave.allocated
#print axioms Kasumi.Drive.Wave.Settings.prescribed
#print axioms Kasumi.Drive.Wave.Settings.finite
