import drive_pressure
import wave_heat_rational

/-! WP 53. Exact displacement of a plane in a forward observation box, including open sonic endpoints. Bounds apply to spatial slices and space-time. -/
noncomputable section

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t : ℝ}

/-- Exact primitives for a front whose speed is clipped by the observation box. -/
def clipped {K : Type*} [LinearOrder K] [Neg K] (R z : K) := min R (max (-R) z)

def ramp {K : Type*} [Field K] [LinearOrder K] (s : K) :=
  if s ≤ 1 then s/2 else 1-1/(2*s)

def area {K : Type*} [Field K] [LinearOrder K] (s : K) :=
  if 0 ≤ s then ramp s else -ramp (-s)

theorem neg_clipped (hR : 0 ≤ R) (s : ℝ) : clipped R (-s) = -clipped R s := by
  unfold clipped
  rcases le_total s (-R) with h | h
  · rw [max_eq_left h, min_eq_right (by linarith : -R ≤ R), neg_neg,
      min_eq_left (le_trans (by linarith : R ≤ -s) (le_max_right _ _))]
  rcases le_total s R with g | g
  · rw [max_eq_right h,min_eq_right g,max_eq_right (by linarith : -R ≤ -s),
      min_eq_right (by linarith : -s ≤ R)]
  rw [max_eq_right h,min_eq_left g,max_eq_left (by linarith : -s ≤ -R),
    min_eq_right (by linarith : -R ≤ R)]

theorem clipped_mono (R : ℝ) : Monotone (clipped R) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

theorem clipped_continuous (R s : ℝ) : Continuous fun t : ℝ => clipped R (s*t) := by
  unfold clipped
  fun_prop

theorem primitive (R s : ℝ) :
    (∫ t in (0:ℝ)..R, s*t) = R^2*(s/2) := by
  have h (t : ℝ) : HasDerivAt (fun z : ℝ => z^2*(s/2)) (s*t) t := by
    convert ((hasDerivAt_id' t).pow 2).mul_const (s/2) using 1
    simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
  ring

theorem linear_part (hR : 0 ≤ R) (hs : 0 ≤ s) (ht : 0 ≤ t) (g : s*t ≤ R) :
    (∫ u in (0:ℝ)..t, clipped R (s*u)) = t^2*(s/2) := by
  rw [← primitive]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro u hu
  have hn : 0 ≤ s*u := mul_nonneg hs hu.1
  change clipped R (s*u) = s*u
  rw [clipped,max_eq_right (by linarith : -R ≤ s*u),
    min_eq_right ((mul_le_mul_of_nonneg_left hu.2 hs).trans g)]

theorem ramp_integral (hR : 0 ≤ R) (hs : 0 ≤ s) :
    (∫ t in (0:ℝ)..R, clipped R (s*t)) = R^2*ramp s := by
  rw [ramp]
  split_ifs with h
  · exact linear_part hR hs hR (mul_le_of_le_one_left hR h)
  have hp : 0 < s := by linarith
  have h₀ : 0 ≤ R/s := div_nonneg hR hp.le
  have h₁ : R/s ≤ R := div_le_self hR (le_of_not_ge h)
  have hi := (clipped_continuous R s).intervalIntegrable (μ := volume)
  have e : (∫ t in R/s..R, clipped R (s*t)) = (∫ _ in R/s..R, R) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h₁]
    intro u hu
    have H : R ≤ s*u := by rw [mul_comm]; exact (div_le_iff₀ hp).mp hu.1
    exact min_eq_left (H.trans (le_max_right _ _))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (R/s)) (hi (R/s) R),
    linear_part hR hs h₀ (mul_div_cancel₀ R hp.ne').le,e,intervalIntegral.integral_const,
    smul_eq_mul]
  field_simp
  ring

theorem signed_integral (hR : 0 ≤ R) (s : ℝ) :
    (∫ t in (0:ℝ)..R, clipped R (s*t)) = R^2*area s := by
  rw [area]
  split_ifs with h
  · exact ramp_integral hR h
  have H := ramp_integral hR (show 0 ≤ -s by linarith)
  simp_rw [neg_mul,neg_clipped hR] at H
  rw [intervalIntegral.integral_neg] at H
  rw [mul_neg,← H,neg_neg]

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

def box (R : ℝ) : Set X :=
  {p | p 0 ∈ Icc 0 R ∧ p 1 ∈ Icc (-R) R ∧ p 2 ∈ Icc (-R) R ∧ p 3 ∈ Icc (-R) R}

def square (R l u : ℝ) : Set Vec :=
  {z | z 0 ∈ Ioc l u ∧ z 0 ∈ Icc (-R) R ∧ z 1 ∈ Icc (-R) R ∧ z 2 ∈ Icc (-R) R}

theorem to_box (h : W ⊆ closedBall (0:X) R) (h₀ : ∀ p ∈ W, 0 ≤ p 0) : W ⊆ box R := by
  intro p hp
  have g := fun i => abs_le.mp (Heating.coordinate_bound h p hp i)
  exact ⟨⟨h₀ p hp,(g 0).2⟩,g 1,g 2,g 3⟩

theorem measurable_box (R : ℝ) : MeasurableSet (box R) :=
  (measurableSet_Icc.preimage (measurable_pi_apply 0)).inter
  ((measurableSet_Icc.preimage (measurable_pi_apply 1)).inter
  ((measurableSet_Icc.preimage (measurable_pi_apply 2)).inter
   (measurableSet_Icc.preimage (measurable_pi_apply 3))))

theorem cross (hR : 0 ≤ R) (z : Vec) : slice t z ∈ box R ↔
    t ∈ Icc 0 R ∧ z ∈ closedBall 0 R := by
  change t ∈ Icc 0 R ∧ z 0 ∈ Icc (-R) R ∧ z 1 ∈ Icc (-R) R ∧ z 2 ∈ Icc (-R) R ↔ _
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR]
  simp only [Real.norm_eq_abs,abs_le,mem_Icc]
  constructor
  · rintro ⟨a,b,c,d⟩
    refine ⟨a,fun i => ?_⟩
    fin_cases i
    · exact b
    · exact c
    · exact d
  · exact fun h => ⟨h.1,h.2 0,h.2 1,h.2 2⟩

theorem clipped_difference (hR : 0 ≤ R) (h : l ≤ u) :
    ENNReal.ofReal (min u R - max l (-R)) = ENNReal.ofReal (clipped R u - clipped R l) := by
  by_cases g : u ≤ -R
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr ((min_le_left u R).trans
      (g.trans (le_max_right l _)))),clipped,clipped,max_eq_left g,max_eq_left (h.trans g),
      sub_self,ENNReal.ofReal_zero]
  by_cases k : R ≤ l
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr ((min_le_right u R).trans
      (k.trans (le_max_left _ _)))),clipped,clipped,min_eq_left ((k.trans h).trans (le_max_right _ _)),
      min_eq_left (k.trans (le_max_right _ _)),sub_self,ENNReal.ofReal_zero]
  rw [clipped,clipped,max_eq_right (le_of_not_ge g),
    min_eq_right (max_le (by linarith : -R ≤ R) (le_of_not_ge k)),max_comm l,min_comm u]

theorem square_volume (hR : 0 ≤ R) (h : l ≤ u) :
    volume (square R l u) = ENNReal.ofReal ((clipped R u - clipped R l)*(2*R)^2) := by
  let P (I : Set ℝ) := (univ.pi ![I,Icc (-R) R,Icc (-R) R] : Set Vec)
  have hp (I : Set ℝ) (z : Vec) :
      z ∈ P I ↔ z 0 ∈ I ∧ z 1 ∈ Icc (-R) R ∧ z 2 ∈ Icc (-R) R := by
    constructor
    · exact fun f => ⟨f 0 trivial,f 1 trivial,f 2 trivial⟩
    rintro ⟨f,g,k⟩ i _
    fin_cases i
    · exact f
    · exact g
    · exact k
  have hv (I : Set ℝ) : volume (P I) = volume I * ENNReal.ofReal ((2*R)^2) := by
    unfold P
    rw [volume_pi_pi,Fin.prod_univ_three,pow_two,ENNReal.ofReal_mul (by positivity)]
    simp [Real.volume_Icc,sub_neg_eq_add,two_mul,mul_assoc]
  have lo : P (Ioc (max l (-R)) (min u R)) ⊆ square R l u := by
    intro z hz
    obtain ⟨⟨a,b⟩,c⟩ := (hp _ z).mp hz
    exact ⟨⟨(max_lt_iff.mp a).1,(le_min_iff.mp b).1⟩,
      ⟨(max_lt_iff.mp a).2.le,(le_min_iff.mp b).2⟩,c⟩
  have hi : square R l u ⊆ P (Icc (max l (-R)) (min u R)) := by
    rintro z ⟨a,b,c⟩
    exact (hp _ z).mpr ⟨⟨max_le a.1.le b.1,le_min a.2 b.2⟩,c⟩
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr (clipped_mono R h)),← clipped_difference hR h]
  have i := measure_mono (μ := volume) lo
  have j := measure_mono (μ := volume) hi
  rw [hv,Real.volume_Ioc] at i
  rw [hv,Real.volume_Icc] at j
  exact le_antisymm j i

theorem slice_integral (hw : MeasurableSet W) :
    volume W = ∫⁻ t, volume (slice t ⁻¹' W) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Slot => ℝ) 0).symm
  have ep : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Slot => ℝ) 0).symm _
  rw [← ep.measure_preimage_emb e.measurableEmbedding W]
  change volume.prod volume (e ⁻¹' W) = _
  exact Measure.prod_apply (e.measurable hw)

theorem volume_box (hR : 0 ≤ R) :
    volume (box R) = ENNReal.ofReal (R*(2*R)^3) := by
  rw [slice_integral (measurable_box R),ENNReal.ofReal_mul hR,mul_comm]
  calc
    _ = ∫⁻ _ in Icc 0 R, ENNReal.ofReal ((2*R)^3) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ Icc 0 R
      · have H : slice t ⁻¹' box R = closedBall (0 : Vec) R := by
          ext z; simp only [mem_preimage,cross hR,ht,true_and]
        rw [indicator_of_mem ht,H,Real.volume_pi_closedBall _ hR]
        simp [Axis]
      · have H : slice t ⁻¹' box R = ∅ := by
          ext z; simp [cross hR,ht]
        rw [indicator_of_not_mem ht,H,measure_empty]
    _ = _ := by rw [setLIntegral_const,Real.volume_Icc,sub_zero]

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

open Impact.Atlas
open scoped symmDiff

def sweep (W : Set X) (s u : ℝ) := changed (Shock.plane s) (Shock.plane u) ∩ W

theorem sweep_meas (hw : MeasurableSet W) (s u : ℝ) :
    MeasurableSet (sweep W s u) :=
  ((lower_meas _).symmDiff (lower_meas _)).inter hw

theorem sweep_flip (W : Set X) (s u : ℝ) : sweep W s u = sweep W u s := by
  simp only [sweep,changed,symmDiff_comm]

theorem mismatch (hw : IsCompact W) (M c r x : ℝ) :
    displaced W ((chart M hw).pattern x) ((chart M hw).plan c r) = sweep W (M-x) (M-c) := by
  rw [displaced,Chart.center]
  unfold sweep
  congr 1
  ext z
  simp only [chart,Chart.pattern,separator,select,changed,mem_symmDiff,Validation.Moving.lower,mem_setOf_eq]
  split_ifs <;> simp_all only [ne_eq,not_false_eq_true,not_true_eq_false,
    and_true,true_and,false_and,and_false,or_true,true_or,false_or,or_false,Bool.false_eq_true,
    Bool.true_eq_false,eq_self]

theorem sweep_slice (ht : t ∈ Icc 0 R) (h : s ≤ u) :
    slice t ⁻¹' sweep (box R) s u = square R (s*t) (u*t) := by
  ext z
  have g := fibre_iff (g := Shock.plane s) (h := Shock.plane u) rfl (z 0) ![t,z 1,z 2]
  change ins 1 (z 0) ![t,z 1,z 2] ∈ changed (Shock.plane s) (Shock.plane u) ↔
    z 0 ∈ Ioc (min (s*t) (u*t)) (max (s*t) (u*t)) at g
  have hz : ins (1 : Slot) (z 0) ![t,z 1,z 2] = slice t z := by
    ext i
    fin_cases i <;> rfl
  rw [hz,min_eq_left (mul_le_mul_of_nonneg_right h ht.1),
    max_eq_right (mul_le_mul_of_nonneg_right h ht.1)] at g
  simp only [sweep,mem_preimage,mem_inter_iff,g,box,mem_setOf_eq,square]
  exact and_congr_right fun _ => and_iff_right ht

theorem sweep_section (ht : t ∈ Icc 0 R) (h : s ≤ u) :
    volume (slice t ⁻¹' sweep (box R) s u) =
      ENNReal.ofReal ((clipped R (u*t) - clipped R (s*t)) * (2*R)^2) := by
  rw [sweep_slice ht h]
  exact square_volume (ht.1.trans ht.2) (mul_le_mul_of_nonneg_right h ht.1)

theorem sweep_section_abs (ht : t ∈ Icc 0 R) (s u : ℝ) :
    volume (slice t ⁻¹' sweep (box R) s u) =
      ENNReal.ofReal (|clipped R (u*t) - clipped R (s*t)| * (2*R)^2) := by
  rcases le_total s u with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr
      (clipped_mono R (mul_le_mul_of_nonneg_right h ht.1))),sweep_section ht h]
  rw [sweep_flip,sweep_section ht h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (clipped_mono R (mul_le_mul_of_nonneg_right h ht.1)))]

theorem sweep_empty (ht : t ∉ Icc 0 R) (s u : ℝ) :
    slice t ⁻¹' sweep (box R) s u = ∅ := by
  ext z
  exact iff_of_false (fun hz => ht hz.2.1) (not_mem_empty z)

theorem sweep_volume (hR : 0 ≤ R) (h : s ≤ u) :
    volume (sweep (box R) s u) = ENNReal.ofReal ((area u-area s)*R^2*(2*R)^2) := by
  let f (t : ℝ) := (clipped R (u*t) - clipped R (s*t)) * (2*R)^2
  have h₁ : Continuous f :=
    ((clipped_continuous R u).sub (clipped_continuous R s)).mul continuous_const
  have h₂ : 0 ≤ᵐ[volume.restrict (Icc 0 R)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (sub_nonneg.mpr (clipped_mono R
      (mul_le_mul_of_nonneg_right h ht.1))) (sq_nonneg _)
  rw [slice_integral (sweep_meas (measurable_box R) s u)]
  calc
    _ = ∫⁻ t in Icc 0 R, ENNReal.ofReal (f t) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ Icc 0 R
      · rw [indicator_of_mem ht,sweep_section ht h]
      rw [indicator_of_not_mem ht,sweep_empty ht,measure_empty]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal h₁.integrableOn_Icc h₂,
        integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hR]
      unfold f
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub
        ((clipped_continuous R u).intervalIntegrable _ _)
        ((clipped_continuous R s).intervalIntegrable _ _),
        signed_integral hR u,signed_integral hR s]
      congr 1
      ring

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

theorem clipped_dist (R : ℝ) (h : s ≤ u) :
    clipped R u - clipped R s ≤ u-s := by
  have a := le_max_right (-R) u
  have b := le_max_right (-R) s
  have c := le_max_left (-R) u
  have d := le_max_left (-R) s
  have e : max (-R) u-max (-R) s ≤ u-s := by
    rcases le_total u (-R) with H|H
    · rw [max_eq_left H]; linarith
    rw [max_eq_right H]; linarith
  unfold clipped
  rcases le_total R (max (-R) s) with H|H
  · rw [min_eq_left H]; linarith [min_le_left R (max (-R) u)]
  rw [min_eq_right H]
  linarith [min_le_right R (max (-R) u)]

theorem area_mono : Monotone (area (K := ℝ)) := by
  intro a b h
  have m := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := (1:ℝ))
    zero_le_one ((clipped_continuous 1 a).intervalIntegrable _ _)
    ((clipped_continuous 1 b).intervalIntegrable _ _) (fun t ht =>
    clipped_mono 1 (mul_le_mul_of_nonneg_right h ht.1))
  simpa only [signed_integral zero_le_one,one_pow,one_mul] using m

theorem area_distance (h : s ≤ u) : area u-area s ≤ (u-s)/2 := by
  have i := (clipped_continuous 1 u).sub (clipped_continuous 1 s)
  have j : Continuous fun t : ℝ => (u-s)*t := continuous_const.mul continuous_id
  have m := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := (1:ℝ))
    zero_le_one (i.intervalIntegrable _ _) (j.intervalIntegrable _ _) (by
      intro t ht
      rw [sub_mul]
      exact clipped_dist 1 (mul_le_mul_of_nonneg_right h ht.1))
  rw [intervalIntegral.integral_sub ((clipped_continuous 1 u).intervalIntegrable _ _)
    ((clipped_continuous 1 s).intervalIntegrable _ _),
    signed_integral zero_le_one,signed_integral zero_le_one,primitive] at m
  simpa only [one_pow,one_mul] using m

theorem area_continuous : Continuous (area (K := ℝ)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro s u
  rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq]
  rcases le_total s u with h|h
  · rw [abs_sub_comm,abs_sub_comm s,abs_of_nonneg (sub_nonneg.mpr (area_mono h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [area_distance h]
  rw [abs_of_nonneg (sub_nonneg.mpr (area_mono h)),abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [area_distance h]

theorem sweep_volume_abs (hR : 0 ≤ R) (s u : ℝ) :
    volume (sweep (box R) s u) = ENNReal.ofReal (|area u-area s| *R^2*(2*R)^2) := by
  rcases le_total s u with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (area_mono h)),sweep_volume hR h]
  rw [sweep_flip,sweep_volume hR h,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (area_mono h))]

/-- A center and radius bound the speed. Only strengths strictly above one are physical. -/
def start {K : Type*} [Field K] [LinearOrder K] (c r : K) := max 1 (c-r)

def reach {K : Type*} [Field K] [LinearOrder K] (f : K → K) (M c r : K) :=
  max (f (M-start c r)-f (M-c)) (f (M-c)-f (M-(c+r)))

def interval (c r : ℝ) := Ioi 1 ∩ closedBall c r

theorem interval_ends (hc : 1 < c) (hr : 0 ≤ r) :
    start c r ≤ c ∧ c ≤ c+r :=
  ⟨max_le hc.le (sub_le_self _ hr),le_add_of_nonneg_right hr⟩

theorem interval_contains (hx : x ∈ interval c r) : x ∈ Icc (start c r) (c+r) := by
  obtain ⟨i,j⟩ := hx
  rw [Real.closedBall_eq_Icc] at j
  exact ⟨max_le (le_of_lt i) j.1,j.2⟩

theorem reach_bounds {f : ℝ → ℝ} (hf : Monotone f) (hx : x ∈ interval c r) :
    |f (M-c)-f (M-x)| ≤ reach f M c r := by
  obtain ⟨g,h⟩ := interval_contains hx
  have l := hf (sub_le_sub_left g M)
  have u := hf (sub_le_sub_left h M)
  rw [abs_le,reach]
  exact ⟨by linarith [le_max_left (f (M-start c r)-f (M-c)) (f (M-c)-f (M-(c+r)))],
    le_max_of_le_right (sub_le_sub_left u _)⟩

theorem reach_nonneg {f : ℝ → ℝ} (hf : Monotone f) (M : ℝ) (hc : 1 < c) (hr : 0 ≤ r) :
    0 ≤ reach f M c r :=
  (abs_nonneg _).trans (reach_bounds hf (x := c) ⟨hc,mem_closedBall_self hr⟩)

theorem sharp_reach {f : ℝ → ℝ} (hf : Monotone f) (h : Continuous f) (M : ℝ)
    (hc : 1 < c) (hr : 0 ≤ r) :
    IsLUB ((fun x => |f (M-c)-f (M-x)|) '' interval c r) (reach f M c r) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact reach_bounds hf hx
  intro b hb
  have g : ∀ x ∈ interval c r, |f (M-c)-f (M-x)| ≤ b :=
    fun x hx => hb (mem_image_of_mem _ hx)
  apply max_le
  · have L : f (M-start c r)-f (M-c) ≤ b := by
      by_cases hr' : r = 0
      · subst r
        simpa [start,max_eq_right hc.le] using g c ⟨hc,mem_closedBall_self le_rfl⟩
      have hu : start c r < c+r := lt_of_le_of_lt (interval_ends hc hr).1
        (lt_add_of_pos_right _ (lt_of_le_of_ne hr (Ne.symm hr')))
      have e : start c r ∈ closure (interval c r) := by
        have incl : Ioo (start c r) (c+r) ⊆ interval c r := by
          intro x hx
          rw [interval,Real.closedBall_eq_Icc]
          exact ⟨(le_max_left _ _).trans_lt hx.1,
            (le_max_right _ _).trans hx.1.le,hx.2.le⟩
        apply closure_mono incl
        rw [closure_Ioo hu.ne]
        exact ⟨le_rfl,hu.le⟩
      have j : Continuous fun x => f (M-x)-f (M-c) := by fun_prop
      exact closure_minimal (t := {x | f (M-x)-f (M-c) ≤ b})
        (fun x hx => (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (g x hx)))
        (isClosed_le j continuous_const) e
    exact L
  have H : c+r ∈ interval c r := by
    rw [interval,Real.closedBall_eq_Icc]
    exact ⟨show 1 < c+r by linarith, by linarith,le_rfl⟩
  exact (le_abs_self _).trans (g _ H)

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

/-- Largest displacement inside the box over a whole time window.
When both waves move in the same direction, the maximum occurs at first exit. -/
def maximum {K : Type*} [Field K] [LinearOrder K] (s u : K) :=
  if 0 ≤ s then (u-s)/max 1 u
  else if u ≤ 0 then (u-s)/max 1 (-s)
  else clipped 1 u - clipped 1 s

def window {K : Type*} [Field K] [LinearOrder K] (M c r : K) :=
  max (maximum (M-c) (M-start c r)) (maximum (M-(c+r)) (M-c))

def Attains (R s u d : ℝ) :=
  (∀ t ∈ Icc 0 R, clipped R (u*t)-clipped R (s*t) ≤ R*d) ∧
    ∃ t ∈ Icc 0 R, clipped R (u*t)-clipped R (s*t) = R*d

theorem attained_right (hR : 0 ≤ R) (hs : 0 ≤ s) (h : s ≤ u) :
    Attains R s u ((u-s)/max 1 u) := by
  let b := R/max 1 u
  have hb : 0 ≤ b := by unfold b; positivity
  have h₁ : b ≤ R := div_le_self hR (le_max_left _ _)
  have h₂ : u*b ≤ R := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 u) hb).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have eq : (u-s)*b = R*((u-s)/max 1 u) := by unfold b; ring
  have atB : clipped R (u*b)-clipped R (s*b) = R*((u-s)/max 1 u) := by
    have j := mul_le_mul_of_nonneg_right h hb
    have q := mul_nonneg hs hb
    rw [clipped,clipped,max_eq_right (by linarith : -R ≤ u*b),min_eq_right h₂,
      max_eq_right (by linarith : -R ≤ s*b),min_eq_right (j.trans h₂),← sub_mul,eq]
  refine ⟨?_,b,⟨hb,h₁⟩,atB⟩
  intro t ht
  rcases le_total t b with g|g
  · refine (clipped_dist R (mul_le_mul_of_nonneg_right h ht.1)).trans ?_
    rw [← sub_mul,← eq]
    exact mul_le_mul_of_nonneg_left g (sub_nonneg.mpr h)
  rcases le_total u 1 with k|k
  · have e : b = R := by simp [b,max_eq_left k]
    rw [le_antisymm (ht.2.trans e.ge) g]
    exact atB.le
  have e : u*b = R := by
    unfold b
    rw [max_eq_right k,mul_div_cancel₀ R (by linarith)]
  have j : clipped R (u*t) ≤ clipped R (u*b) := by
    rw [e,clipped,clipped,max_eq_right (by linarith : -R ≤ R),min_self]
    exact min_le_left _ _
  rw [← atB]
  exact sub_le_sub j (clipped_mono R (mul_le_mul_of_nonneg_left g hs))

theorem clipped_scale (hR : 0 ≤ R) (s : ℝ) :
    clipped R (s*R) = R*clipped 1 s := by
  rw [clipped,clipped,mul_min_of_nonneg _ _ hR,mul_max_of_nonneg _ _ hR,
    mul_one,mul_neg_one,mul_comm s]

theorem attained (hR : 0 ≤ R) (h : s ≤ u) : Attains R s u (maximum s u) := by
  rw [maximum]
  split_ifs with i j
  · exact attained_right hR i h
  · have a := attained_right hR (neg_nonneg.mpr j) (neg_le_neg h)
    unfold Attains at a
    simp_rw [neg_mul,neg_clipped hR,neg_sub_neg] at a
    exact a
  have e : clipped R (u*R)-clipped R (s*R) = R*(clipped 1 u-clipped 1 s) := by
    rw [clipped_scale hR,clipped_scale hR,mul_sub]
  refine ⟨?_,R,⟨hR,le_refl _⟩,e⟩
  intro t ht
  rw [← e]
  exact sub_le_sub (clipped_mono R (mul_le_mul_of_nonneg_left ht.2 (le_of_not_ge j)))
    (clipped_mono R (mul_le_mul_of_nonpos_left ht.2 (le_of_not_ge i)))

theorem section_bound (hc : 1 < c) (hr : 0 ≤ r) (M : ℝ) (ht : t ∈ Icc 0 R) :
    reach (fun z => clipped R (z*t)) M c r ≤ R*window M c r := by
  have hR := ht.1.trans ht.2
  have hs := interval_ends hc hr
  rw [window,mul_max_of_nonneg _ _ hR]
  exact max_le_max ((attained hR (sub_le_sub_left hs.1 M)).1 t ht)
    ((attained hR (sub_le_sub_left hs.2 M)).1 t ht)

theorem reach_section (R : ℝ) (ht : 0 ≤ t) (M : ℝ) (hc : 1 < c) (hr : 0 ≤ r) :
    IsLUB ((fun x => |clipped R ((M-c)*t)-clipped R ((M-x)*t)|) '' interval c r)
      (reach (fun z => clipped R (z*t)) M c r) := by
  refine sharp_reach (fun _ _ h => clipped_mono R (mul_le_mul_of_nonneg_right h ht)) ?_ M hc hr
  unfold clipped
  fun_prop

theorem section_iff (hR : 0 ≤ R) (hc : 1 < c) (hr : 0 ≤ r) (M y : ℝ) :
    (∀ t ∈ Icc 0 R, ∀ x ∈ interval c r,
      |clipped R ((M-c)*t)-clipped R ((M-x)*t)| ≤ y) ↔ R*window M c r ≤ y := by
  constructor
  · intro k
    have b : ∀ t ∈ Icc 0 R, reach (fun z => clipped R (z*t)) M c r ≤ y := by
      intro t ht
      apply (reach_section R ht.1 M hc hr).2
      rintro _ ⟨x,hx,rfl⟩
      exact k t ht x hx
    have hs := interval_ends hc hr
    obtain ⟨t,ht,et⟩ := (attained hR (sub_le_sub_left hs.1 M)).2
    obtain ⟨z,hz,ez⟩ := (attained hR (sub_le_sub_left hs.2 M)).2
    rw [window,mul_max_of_nonneg _ _ hR,← et,← ez]
    exact max_le ((le_max_left _ _).trans (b _ ht)) ((le_max_right _ _).trans (b _ hz))
  · intro k t ht x hx
    exact ((reach_section R ht.1 M hc hr).1 (mem_image_of_mem _ hx)).trans
      ((section_bound hc hr M ht).trans k)

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

/-- Worst swept four-volume and worst spatial three-volume on a forward box. -/
def total {K : Type*} [Field K] [LinearOrder K] (M c r R : K) :=
  reach area M c r * R^2*(2*R)^2

def instant {K : Type*} [Field K] [LinearOrder K] (M c r R : K) :=
  R*window M c r * (2*R)^2

def atTime {K : Type*} [Field K] [LinearOrder K] (M c r R t : K) :=
  if 0 ≤ t ∧ t ≤ R then reach (fun z => clipped R (z*t)) M c r * (2*R)^2 else 0

theorem total_nonnegative (M R : ℝ) (hc : 1 < c) (hr : 0 ≤ r) :
    0 ≤ total M c r R := by
  have g := reach_nonneg area_mono M hc hr
  unfold total
  positivity

theorem instant_nonnegative (M : ℝ) (hc : 1 < c) (hr : 0 ≤ r) (hR : 0 ≤ R) :
    0 ≤ instant M c r R := by
  have k := (reach_nonneg (fun _ _ h => clipped_mono R
    (mul_le_mul_of_nonneg_right h le_rfl)) M hc hr).trans (section_bound hc hr M ⟨le_rfl,hR⟩)
  exact mul_nonneg k (sq_nonneg _)

theorem total_iff (M y : ℝ) (hc : 1 < c) (hr : 0 ≤ r) (hR : 0 ≤ R) :
    (∀ x ∈ interval c r, volume.real (sweep (box R) (M-x) (M-c)) ≤ y) ↔
      total M c r R ≤ y := by
  have eq (x : ℝ) : volume.real (sweep (box R) (M-x) (M-c)) =
      |area (M-c)-area (M-x)| *R^2*(2*R)^2 := by
    rw [Measure.real,sweep_volume_abs hR,ENNReal.toReal_ofReal (by positivity)]
  simp_rw [eq]
  by_cases h : R = 0
  · subst R
    have h₀ : c ∈ interval c r := ⟨hc,mem_closedBall_self hr⟩
    constructor
    · intro p
      simpa [total] using p c h₀
    intro p x _
    simpa [total] using p
  have h₁ : 0 < R^2 := by positivity
  have h₂ : 0 < (2*R)^2 := by positivity
  constructor
  · intro p
    rw [total,← le_div_iff₀ h₂,← le_div_iff₀ h₁]
    apply (sharp_reach area_mono area_continuous M hc hr).2
    rintro _ ⟨x,hx,rfl⟩
    exact (le_div_iff₀ h₁).mpr ((le_div_iff₀ h₂).mpr (p x hx))
  intro p x hx
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (reach_bounds area_mono hx) h₁.le) h₂.le).trans p

theorem instant_iff (M y : ℝ) (hc : 1 < c) (hr : 0 ≤ r) (hR : 0 ≤ R) :
    (∀ t : ℝ, ∀ x ∈ interval c r,
      volume.real (slice t ⁻¹' sweep (box R) (M-x) (M-c)) ≤ y) ↔ instant M c r R ≤ y := by
  have eq (t : ℝ) (ht : t ∈ Icc 0 R) (x : ℝ) :
      volume.real (slice t ⁻¹' sweep (box R) (M-x) (M-c)) =
      |clipped R ((M-c)*t)-clipped R ((M-x)*t)| * (2*R)^2 := by
    rw [Measure.real,sweep_section_abs ht,ENNReal.toReal_ofReal (by positivity)]
  constructor
  · intro p
    by_cases h : R = 0
    · have g := (measureReal_nonneg).trans (p 0 c ⟨hc,mem_closedBall_self hr⟩)
      simpa [h,instant] using g
    have h₂ : 0 < (2*R)^2 := by positivity
    rw [instant,← le_div_iff₀ h₂,← section_iff hR hc hr]
    intro t ht x hx
    rw [le_div_iff₀ h₂,← eq t ht x]
    exact p t x hx
  intro g t x hx
  by_cases ht : t ∈ Icc 0 R
  · rw [eq t ht]
    exact (mul_le_mul_of_nonneg_right ((section_iff hR hc hr M _).mpr le_rfl t ht x hx)
      (sq_nonneg _)).trans g
  rw [sweep_empty ht,measureReal_empty]
  exact (instant_nonnegative M hc hr hR).trans g

theorem at_time_iff (M t y : ℝ) (hc : 1 < c) (hr : 0 ≤ r) (hR : 0 ≤ R) :
    (∀ x ∈ interval c r, volume.real (slice t ⁻¹' sweep (box R) (M-x) (M-c)) ≤ y) ↔
      atTime M c r R t ≤ y := by
  have h₀ : c ∈ interval c r := ⟨hc,mem_closedBall_self hr⟩
  unfold atTime
  split_ifs with h
  · have ht : t ∈ Icc 0 R := h
    have eq (x : ℝ) : volume.real (slice t ⁻¹' sweep (box R) (M-x) (M-c)) =
        |clipped R ((M-c)*t)-clipped R ((M-x)*t)| * (2*R)^2 := by
      rw [Measure.real,sweep_section_abs ht,ENNReal.toReal_ofReal (by positivity)]
    simp_rw [eq]
    by_cases z : R = 0
    · have hz : (2*R)^2 = 0 := by rw [z]; norm_num
      simp_rw [hz,mul_zero]
      exact ⟨fun p => p c h₀,fun p _ _ => p⟩
    have h₂ : 0 < (2*R)^2 := by positivity
    have j := reach_section R ht.1 M hc hr
    constructor
    · intro p
      rw [← le_div_iff₀ h₂]
      apply j.2
      rintro _ ⟨x,hx,rfl⟩
      exact (le_div_iff₀ h₂).mpr (p x hx)
    intro g x hx
    exact (mul_le_mul_of_nonneg_right (j.1 (mem_image_of_mem _ hx)) h₂.le).trans g
  have ht : t ∉ Icc 0 R := h
  simp_rw [sweep_empty ht,measureReal_empty]
  exact ⟨fun p => p c h₀,fun p _ _ => p⟩

theorem sonic_example :
    total (1:ℝ) 2 1 1 = 2 ∧
    ∀ x ∈ interval 2 1, volume.real (sweep (box 1) (1-x) (1-2)) < 2 := by
  constructor
  · norm_num [total,reach,area,ramp,start,max_def]
  intro x hx
  have g : 1 < x := hx.1
  have i := (interval_contains hx).2
  have low : area (-2:ℝ) ≤ area (1-x) := area_mono (by linarith)
  rw [show area (-2:ℝ) = -(3/4) by norm_num [area,ramp]] at low
  have high : area (1-x) < 0 := by
    rw [area,if_neg (by linarith : ¬ 0 ≤ 1-x),ramp]
    split_ifs with a
    · linarith
    have k := (div_lt_iff₀ (by linarith : 0 < 2 * -(1-x))).mpr
      (by linarith : (1:ℝ) < 1*(2 * -(1-x)))
    linarith
  rw [Measure.real,sweep_volume_abs zero_le_one,ENNReal.toReal_ofReal (by positivity)]
  have a : area ((1:ℝ)-2) = -1/2 := by norm_num [area,ramp]
  rw [a]
  rcases le_total (-1/2) (area (1-x)) with h|h
  · rw [abs_of_nonpos (by linarith : -1/2-area (1-x) ≤ 0)]; linarith
  rw [abs_of_nonneg (by linarith : 0 ≤ -1/2-area (1-x))]; linarith

end Kasumi.Drive.Wave

namespace Kasumi.Drive.Wave
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

variable {M Y Z a b x c r L J : ℝ} {p q : Active.Mixed} {W : Set X}

variable {R s t l u : ℝ}

open Impact.Atlas

def allowance {K : Type*} [Field K] (n : ℕ) (g J V D : K) :=
  g^n * V + ((g+J)^n-g^n)*D

def whole {K : Type*} [Field K] [LinearOrder K] (n : ℕ) (M c r L J R : K) :=
  allowance n (L*r) J (R*(2*R)^3) (total M c r R)

def eachSlice {K : Type*} [Field K] [LinearOrder K] (n : ℕ) (M c r L J R : K) :=
  allowance n (L*r) J ((2*R)^3) (instant M c r R)

def fixedSlice {K : Type*} [Field K] [LinearOrder K] (n : ℕ) (M c r L J R t : K) :=
  allowance n (L*r) J ((2*R)^3) (atTime M c r R t)

theorem majorize (n : ℕ) {g J V D : ℝ} {v d : ℝ≥0∞}
    (h : 0 ≤ g) (j : 0 ≤ J) (hv : 0 ≤ V) (hd : 0 ≤ D)
    (hm : v ≤ ENNReal.ofReal V) (hb : d ≤ ENNReal.ofReal D) :
    budget n g J v (min v d) ≤ ENNReal.ofReal (allowance n g J V D) := by
  have k := sub_nonneg.mpr (pow_le_pow_left₀ h (le_add_of_nonneg_right j) n)
  rw [budget,allowance,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul k]
  exact add_le_add (mul_le_mul_left' hm _) (mul_le_mul_left' ((min_le_right _ _).trans hb) _)

theorem volume_upper (hR : 0 ≤ R) (h : W ⊆ box R) :
    (volume.restrict W) univ ≤ ENNReal.ofReal (R*(2*R)^3) := by
  rw [Measure.restrict_apply_univ,← volume_box hR]
  exact measure_mono h

theorem slice_upper (hR : 0 ≤ R) (h : W ⊆ box R) (t : ℝ) :
    (volume.restrict (slice t ⁻¹' W)) univ ≤ ENNReal.ofReal ((2*R)^3) := by
  have hi : slice t ⁻¹' W ⊆ closedBall (0:Vec) R :=
    fun z hz => ((cross hR z).mp (h hz)).2
  rw [Measure.restrict_apply_univ]
  exact (measure_mono hi).trans_eq (by rw [Real.volume_pi_closedBall _ hR]; simp [Axis])

theorem swept_bound (hw : IsCompact W) (h : W ⊆ box R) (hR : 0 ≤ R) (hc : 1 < c)
    (hr : 0 ≤ r) (hx : x ∈ interval c r) (M : ℝ) :
    (volume.restrict W) (displaced W ((chart M hw).pattern x) ((chart M hw).plan c r)) ≤
      ENNReal.ofReal (total M c r R) := by
  rw [mismatch]
  have e := (total_iff M _ hc hr hR).mpr le_rfl x hx
  have hv : volume (sweep (box R) (M-x) (M-c)) ≠ ⊤ := by
    rw [sweep_volume_abs hR]
    exact ENNReal.ofReal_ne_top
  apply (Measure.restrict_apply_le W _).trans
  apply (measure_mono (show sweep W (M-x) (M-c) ⊆ sweep (box R) (M-x) (M-c) from fun _ z => ⟨z.1,h z.2⟩)).trans
  exact (ENNReal.ofReal_toReal hv).ge.trans (ENNReal.ofReal_le_ofReal e)

theorem section_size (hc : 1 < c) (hr : 0 ≤ r) (hR : 0 ≤ R) (M t : ℝ) :
    0 ≤ atTime M c r R t ∧ atTime M c r R t ≤ instant M c r R := by
  have i := (at_time_iff M t (instant M c r R) hc hr hR)
  exact ⟨measureReal_nonneg.trans ((at_time_iff M t _ hc hr hR).mpr le_rfl
    c ⟨hc,mem_closedBall_self hr⟩),
    i.mp ((instant_iff M _ hc hr hR).mpr le_rfl t)⟩

theorem section_bound_exact (hw : IsCompact W) (h : W ⊆ box R) (hR : 0 ≤ R) (hc : 1 < c)
    (hr : 0 ≤ r) (hx : x ∈ interval c r) (M t : ℝ) :
    (volume.restrict (slice t ⁻¹' W)) (slice t ⁻¹'
      displaced W ((chart M hw).pattern x) ((chart M hw).plan c r)) ≤
      ENNReal.ofReal (atTime M c r R t) := by
  rw [mismatch]
  have e := (at_time_iff M t _ hc hr hR).mpr le_rfl x hx
  have hv : volume (slice t ⁻¹' sweep (box R) (M-x) (M-c)) ≠ ⊤ := by
    by_cases ht : t ∈ Icc 0 R
    · rw [sweep_section_abs ht]
      exact ENNReal.ofReal_ne_top
    rw [sweep_empty ht,measure_empty]
    exact ENNReal.zero_ne_top
  apply (Measure.restrict_apply_le _ _).trans
  apply (measure_mono (preimage_mono (show sweep W (M-x) (M-c) ⊆ sweep (box R) (M-x) (M-c) from fun _ z => ⟨z.1,h z.2⟩))).trans
  exact (ENNReal.ofReal_toReal hv).ge.trans (ENNReal.ofReal_le_ofReal e)

end Kasumi.Drive.Wave

end

#print axioms Kasumi.Drive.Wave.neg_clipped
#print axioms Kasumi.Drive.Wave.clipped_mono
#print axioms Kasumi.Drive.Wave.clipped_continuous
#print axioms Kasumi.Drive.Wave.primitive
#print axioms Kasumi.Drive.Wave.linear_part
#print axioms Kasumi.Drive.Wave.ramp_integral
#print axioms Kasumi.Drive.Wave.signed_integral
#print axioms Kasumi.Drive.Wave.to_box
#print axioms Kasumi.Drive.Wave.measurable_box
#print axioms Kasumi.Drive.Wave.cross
#print axioms Kasumi.Drive.Wave.clipped_difference
#print axioms Kasumi.Drive.Wave.square_volume
#print axioms Kasumi.Drive.Wave.slice_integral
#print axioms Kasumi.Drive.Wave.volume_box
#print axioms Kasumi.Drive.Wave.sweep_meas
#print axioms Kasumi.Drive.Wave.sweep_flip
#print axioms Kasumi.Drive.Wave.mismatch
#print axioms Kasumi.Drive.Wave.sweep_slice
#print axioms Kasumi.Drive.Wave.sweep_section
#print axioms Kasumi.Drive.Wave.sweep_section_abs
#print axioms Kasumi.Drive.Wave.sweep_empty
#print axioms Kasumi.Drive.Wave.sweep_volume
#print axioms Kasumi.Drive.Wave.clipped_dist
#print axioms Kasumi.Drive.Wave.area_mono
#print axioms Kasumi.Drive.Wave.area_distance
#print axioms Kasumi.Drive.Wave.area_continuous
#print axioms Kasumi.Drive.Wave.sweep_volume_abs
#print axioms Kasumi.Drive.Wave.interval_ends
#print axioms Kasumi.Drive.Wave.interval_contains
#print axioms Kasumi.Drive.Wave.reach_bounds
#print axioms Kasumi.Drive.Wave.reach_nonneg
#print axioms Kasumi.Drive.Wave.sharp_reach
#print axioms Kasumi.Drive.Wave.attained_right
#print axioms Kasumi.Drive.Wave.clipped_scale
#print axioms Kasumi.Drive.Wave.attained
#print axioms Kasumi.Drive.Wave.section_bound
#print axioms Kasumi.Drive.Wave.reach_section
#print axioms Kasumi.Drive.Wave.section_iff
#print axioms Kasumi.Drive.Wave.total_nonnegative
#print axioms Kasumi.Drive.Wave.instant_nonnegative
#print axioms Kasumi.Drive.Wave.total_iff
#print axioms Kasumi.Drive.Wave.instant_iff
#print axioms Kasumi.Drive.Wave.at_time_iff
#print axioms Kasumi.Drive.Wave.sonic_example
#print axioms Kasumi.Drive.Wave.majorize
#print axioms Kasumi.Drive.Wave.volume_upper
#print axioms Kasumi.Drive.Wave.slice_upper
#print axioms Kasumi.Drive.Wave.swept_bound
#print axioms Kasumi.Drive.Wave.section_size
#print axioms Kasumi.Drive.Wave.section_bound_exact
