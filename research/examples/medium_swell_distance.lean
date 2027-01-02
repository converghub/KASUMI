import medium_swell_pulse

/-! Bounds in the physical mass on material labels. The trial fields need not
lie in the displacement space or solve any evolution equation. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Testing against the terminal displacement avoids differentiating a
square root at rest. The estimate is valid for a degenerate mass as well. -/
theorem displacement_ball (L : Kernel H) (b : Body) {q v : ℝ → H}
    {t R : ℝ} (ht : 0 ≤ t) (hi : q 0 = 0)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt q (v s) s ∧ ordinary L b (v s) (v s) ≤ R) :
    ordinary L b (q t) (q t) ≤ t^2 * R := by
  rcases ht.eq_or_lt with rfl|hp
  · simp [hi]
  let u := q t
  let G := ordinary L b
  have h : 2*t*G u (q t) ≤ 2*t*G u (q 0) + t*(G u u + t^2*R) := by
    apply cap_path (E:=fun s => 2*t*G u (q s)) hp.le
    intro s hs
    obtain ⟨hd',hv⟩ := hd s hs
    refine ⟨_,((G u).hasFDerivAt.comp_hasDerivAt s hd').const_mul (2*t),?_⟩
    have he := ordinary_positive L b (u - t • v s)
    simp only [map_sub,ContinuousLinearMap.sub_apply,map_smul,ContinuousLinearMap.smul_apply,
      smul_eq_mul,ordinary_swap L b (v s) u] at he
    unfold G
    linarith only [he,mul_le_mul_of_nonneg_left hv (sq_nonneg t)]
  rw [hi,map_zero] at h
  apply le_of_mul_le_mul_left _ hp
  unfold G u at h
  linarith only [h]

variable {M T t : ℝ} {x : ℝ → State Ocean}

theorem swell_distance (hx : OrdinaryMotion (swell M) 0 0 T x) (ht : t ∈ Icc 0 T) :
    ordinary swellL lake ((x t).1 - t • swellWind M) ((x t).1 - t • swellWind M) ≤
      t^2 * (incident M)^2 ∧
    ordinary swellL lake ((x t).2.1 - swellWind M) ((x t).2.1 - swellWind M) ≤
      (incident M)^2 := by
  have hv (s : ℝ) (hs : s ∈ Icc 0 T) :
      ordinary swellL lake ((x s).2.1 - swellWind M) ((x s).2.1 - swellWind M) ≤
        (incident M)^2 := by
    obtain ⟨hl,hq,_⟩ := losses hx hs
    have hh : 0 ≤ heat (x s).2.2 := add_nonneg (Finset.sum_nonneg (fun i _ => hl i)) hq
    have he := (le_max_left ..).trans (swell_coercive (q:=(x s).1) (hx.2 s hs).1)
    linarith only [swell_budget hx hs,he,sq_nonneg (streamPick (x s).1 0),hh,hq]
  refine ⟨displacement_ball swellL lake (q:=fun s => (x s).1 - s • swellWind M)
      (v:=fun s => (x s).2.1 - swellWind M) ht.1 (by simp [hx.1,start]) ?_,hv t ht⟩
  intro s hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
  exact ⟨((hx.2 s hs').2.1.sub ((hasDerivAt_id' s).smul_const (swellWind M))).congr_deriv
    (by rw [one_smul]),hv s hs'⟩

def labelGap (f g : Vec → Vec) (p : Vec) := ∑ i, (f p i - g p i)^2

def massGap (b : Body) (f g : Vec → Vec) := Real.sqrt (∫ p, labelGap f g p ∂b.mass)

theorem label_gap_weight (f g h : Vec → Vec) (p : Vec) (a b : ℝ) :
    a*b*labelGap f h p ≤ (a+b)*b*labelGap f g p + (a+b)*a*labelGap g h p := by
  simp only [labelGap,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  linarith only [sq_nonneg (b*(f p i-g p i) - a*(g p i-h p i))]

/-- Arbitrary measurable fields are allowed. The two known squared gaps
must be integrable, so the conclusion cannot rely on a default integral. -/
theorem mass_gap_triangle (b : Body) {f g h : Vec → Vec}
    (hi : Integrable (labelGap f g) b.mass) (hj : Integrable (labelGap g h) b.mass)
    (hm : AEStronglyMeasurable (labelGap f h) b.mass) :
    Integrable (labelGap f h) b.mass ∧ massGap b f h ≤ massGap b f g + massGap b g h := by
  have hk : Integrable (labelGap f h) b.mass := by
    refine ((hi.const_mul (1+1:ℝ)).add (hj.const_mul (1+1:ℝ))).mono' hm ?_
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ labelGap f h p from
      Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simpa only [mul_one,one_mul,Pi.add_apply] using label_gap_weight f g h p 1 1
  refine ⟨hk,?_⟩
  have hs (a c : ℝ) (ha : massGap b f g < a) (hc : massGap b g h < c) :
      massGap b f h ≤ a + c := by
    have h₁ := Real.sqrt_le_iff.mp ha.le
    have h₂ := Real.sqrt_le_iff.mp hc.le
    have hap := (Real.sqrt_nonneg _).trans_lt ha
    have hcp := (Real.sqrt_nonneg _).trans_lt hc
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    apply le_of_mul_le_mul_left _ (mul_pos hap hcp)
    have hu := integral_mono (hk.const_mul (a*c))
      ((hi.const_mul ((a+c)*c)).add (hj.const_mul ((a+c)*a)))
      (fun p => label_gap_weight f g h p a c)
    simp only [Pi.add_apply] at hu
    rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,
      integral_const_mul,integral_const_mul] at hu
    refine hu.trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁.2 (by positivity : 0 ≤ (a+c)*c))
      (mul_le_mul_of_nonneg_left h₂.2 (by positivity : 0 ≤ (a+c)*a))).trans_eq ?_
    ring
  refine le_of_not_gt (fun hn => ?_)
  let ε := (massGap b f h - (massGap b f g + massGap b g h))/3
  have he : 0 < ε := div_pos (sub_pos.mpr hn) (by norm_num)
  have hε := hs _ _ (lt_add_of_pos_right _ he) (lt_add_of_pos_right _ he)
  unfold ε at hε
  linarith only [hn,hε]

theorem gap_from_mass (L : Kernel H) (u v : H) (p : Vec) :
    labelGap (displ L u) (displ L v) p =
      ∑ i, displ L (u-v) p i * displ L (u-v) p i := by
  simp only [labelGap,displ,inner_sub_right,pow_two]

theorem trial_gap (L : Kernel H) (b : Body) {u v : H} {R : ℝ}
    (hu : ordinary L b (u-v) (u-v) ≤ R^2) (z : Vec → Vec)
    (hz : AEStronglyMeasurable z b.mass)
    (hi : Integrable (labelGap (displ L v) z) b.mass) :
    Integrable (labelGap (displ L u) z) b.mass ∧
      massGap b (displ L u) z ≤ |R| + massGap b (displ L v) z := by
  have hd (w : H) : Continuous (displ L w) :=
    continuous_pi fun i => (L.smooth i).continuous.inner continuous_const
  have hc : Continuous (fun w : Vec => ∑ i, (w i)^2) :=
    continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2)
  have hj : Integrable (labelGap (displ L u) (displ L v)) b.mass :=
    mass_integrable b (hc.comp ((hd u).sub (hd v)))
  have hm : AEStronglyMeasurable (labelGap (displ L u) z) b.mass :=
    hc.comp_aestronglyMeasurable ((hd u).aestronglyMeasurable.sub hz)
  obtain ⟨hk,hh⟩ := mass_gap_triangle b hj hi hm
  refine ⟨hk,hh.trans (add_le_add_right ?_ _)⟩
  rw [massGap,Real.sqrt_le_iff,sq_abs]
  simp_rw [gap_from_mass]
  rw [← ordinary_integral]
  exact ⟨abs_nonneg _,hu⟩

theorem swell_trial_error (hx : OrdinaryMotion (swell M) 0 0 T x) (ht : t ∈ Icc 0 T)
    (q v : Vec → Vec) (hq : AEStronglyMeasurable q lake.mass)
    (hv : AEStronglyMeasurable v lake.mass)
    (iq : Integrable (labelGap (displ swellL (t • swellWind M)) q) lake.mass)
    (iv : Integrable (labelGap (displ swellL (swellWind M)) v) lake.mass) :
    Integrable (labelGap (displ swellL (x t).1) q) lake.mass ∧
    Integrable (labelGap (displ swellL (x t).2.1) v) lake.mass ∧
    massGap lake (displ swellL (x t).1) q ≤
      t * |incident M| + massGap lake (displ swellL (t • swellWind M)) q ∧
    massGap lake (displ swellL (x t).2.1) v ≤
      |incident M| + massGap lake (displ swellL (swellWind M)) v := by
  obtain ⟨ha,hb⟩ := swell_distance hx ht
  rw [← mul_pow] at ha
  obtain ⟨ic,hc⟩ := trial_gap swellL lake ha q hq iq
  obtain ⟨id',hd⟩ := trial_gap swellL lake hb v hv iv
  rw [abs_mul,abs_of_nonneg ht.1] at hc
  exact ⟨ic,id',hc,hd⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.displacement_ball
#print axioms Kasumi.FreeBoundary.Medium.swell_distance
#print axioms Kasumi.FreeBoundary.Medium.label_gap_weight
#print axioms Kasumi.FreeBoundary.Medium.mass_gap_triangle
#print axioms Kasumi.FreeBoundary.Medium.gap_from_mass
#print axioms Kasumi.FreeBoundary.Medium.trial_gap
#print axioms Kasumi.FreeBoundary.Medium.swell_trial_error
