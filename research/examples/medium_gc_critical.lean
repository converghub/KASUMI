import medium_gc_density

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Metric

/-- A smaller ball uses at most half the known mass of the current ball.
The shrinkage can depend on the label and the scale. -/
theorem inner_radius (b : Body) (p : Vec) {d s : ℝ} (hd : 0 < d) (hs : 0 < s) :
    ∃ u ∈ Ioc (0:ℝ) s, b.vol.real (ball p u) ≤ d / 2 * s^3 := by
  let V := volume.real (ball (0 : Vec) 1)
  have ht : Tendsto (fun u : ℝ => u^3 * V) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_id.pow 3).mul (continuous_const (y:=V))).tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨u,hu,hu'⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hs)).and
    (ht.eventually (gt_mem_nhds (by positivity : 0 < d / 2 * s^3)))).exists
  refine ⟨u,hu,?_⟩
  have hn : Module.finrank ℝ Vec = 3 := by simp [Vec,Axis,Module.finrank_pi]
  calc
    _ ≤ volume.real (ball p u) :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (Measure.restrict_le_self _)
    _ = u^3 * V := by
      rw [measureReal_def, Measure.addHaar_ball_of_pos volume p hu.1, hn,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hu.1.le _)]
      rfl
    _ ≤ _ := le_of_lt hu'

theorem critical_shell {b : Body} {p : Vec} {s u c d : ℝ} {f : Vec → ℝ}
    (hs : 0 < s) (hc : 0 ≤ c) (hu : u ≤ s) (hv : d * s^3 ≤ b.vol.real (ball p s))
    (hw : b.vol.real (ball p u) ≤ d / 2 * s^3) (hi : Integrable f b.vol)
    (hf : ∀ x ∈ ball p s, x ∈ b.region → c / s^3 ≤ f x) :
    c * (d / 2) ≤
      (∫ x in ball p s, f x ∂b.vol) - ∫ x in ball p u, f x ∂b.vol := by
  have hsub := ball_subset_ball (x:=p) hu
  rw [← integral_diff measurableSet_ball hi.integrableOn hsub]
  calc
    _ = d / 2 * s^3 * (c / s^3) := by field_simp; ring
    _ ≤ b.vol.real (ball p s \ ball p u) * (c / s^3) := by
      rw [measureReal_diff hsub measurableSet_ball]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ∫ _ in ball p s \ ball p u, c / s^3 ∂b.vol := by
      rw [setIntegral_const,smul_eq_mul]
    _ ≤ _ := by
      apply setIntegral_mono_ae_restrict (integrable_const _).integrableOn hi.integrableOn
      filter_upwards [ae_restrict_of_ae b.vol_inside,
        ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with x hx h
      exact hf x h.1 hx

/-- The singular part dominates the inverse cube below half volume. -/
theorem critical_density {J C R : ℝ} (hj : 0 < J) (hj' : J ≤ C * R)
    (hr : C * R ≤ 1 / 2) :
    ((1 / 2)^4 / C^3) / R^3 ≤ (J - 1)^4 / J^3 := by
  have hm : (1 / 2 : ℝ)^4 ≤ (J - 1)^4 := by
    calc
      _ ≤ (1 - J)^4 := pow_le_pow_left₀ (by norm_num) (by linarith) _
      _ = _ := by ring
  rw [div_div, ← mul_pow]
  exact div_le_div₀ (by positivity) hm (by positivity) (pow_le_pow_left₀ hj.le hj' _)


/-- Only positive upper density is used. The radii need not be dyadic. -/
theorem critical_accumulation {b : Body} {p : Vec} {t R c d : ℝ} {f : ℝ → Vec → ℝ}
    (hd : 0 < d) (hc : 0 ≤ c)
    (hb : ∀ s > (0:ℝ), ∃ r ∈ Ioc (0:ℝ) s, d * r^3 ≤ b.vol.real (ball p r))
    (hi : ∀ᶠ r in 𝓝[<] t, Integrable (f r) b.vol ∧ 0 ≤ᶠ[ae b.vol] f r)
    (hf : ∀ s : ℝ, 0 < s → s ≤ R →
      ∀ᶠ r in 𝓝[<] t, ∀ x ∈ ball p s, x ∈ b.region → c / s^3 ≤ f r x)
    (n : ℕ) (s : ℝ) (hs : 0 < s) (hs' : s ≤ R) :
    ∀ᶠ r in 𝓝[<] t, n * (c * (d/2)) ≤ ∫ x in ball p s, f r x ∂b.vol := by
  induction n generalizing s with
  | zero =>
    filter_upwards [hi] with r h
    rw [Nat.cast_zero, zero_mul]
    exact integral_nonneg_of_ae (ae_mono Measure.restrict_le_self h.2)
  | succ n ih =>
    obtain ⟨w,hw,hv⟩ := hb s hs
    obtain ⟨u,hu,hj⟩ := inner_radius b p hd hw.1
    filter_upwards [hi, hf w hw.1 (hw.2.trans hs'),
      ih u hu.1 (hu.2.trans (hw.2.trans hs'))] with r h hl hprev
    rw [Nat.cast_succ, add_mul, one_mul]
    refine ((add_le_add hprev le_rfl).trans (add_le_of_le_sub_left
      (critical_shell hw.1 hc hu.2 hv hj h.1 hl))).trans ?_
    exact setIntegral_mono_set h.1.integrableOn (ae_restrict_of_ae h.2)
      (Eventually.of_forall (ball_subset_ball hw.2))


/-- A bounded critical compression energy prevents a zero determinant at any
positive-density reference label of the limiting deformation. -/
theorem thick_positive {L : Kernel H} {b : Body} {q : ℝ → H} {a : H} {t E : ℝ}
    (ht : Tendsto q (𝓝[<] t) (𝓝 a))
    (hg : ∀ᶠ r in 𝓝[<] t, q r ∈ Good L b.region)
    (he : ∀ᶠ r in 𝓝[<] t, (∫ x, (vol L (q r) x - 1)^4 / (vol L (q r) x)^3 ∂b.vol) ≤ E)
    {p : Vec} (hp : Thick b p) : 0 < vol L a p := by
  by_contra! hzero
  obtain ⟨K, U, hU, hl⟩ := ((smooth_vol L).contDiffAt (x := (a,p))).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hu⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨d, hd, hb⟩ := hp
  let C : ℝ := K + 1
  have hC : 0 < C := by unfold C; positivity
  let R := min δ (1 / 2 / C)
  have hR : 0 < R := by unfold R; positivity
  let c := (1 / 2 : ℝ)^4 / C^3
  let f (r : ℝ) (x : Vec) := (vol L (q r) x - 1)^4 / (vol L (q r) x)^3
  have hi : ∀ᶠ r in 𝓝[<] t, Integrable (f r) b.vol ∧ 0 ≤ᶠ[ae b.vol] f r := by
    filter_upwards [hg] with r hr
    refine ⟨guard_integrable L b hr, ?_⟩
    filter_upwards [b.vol_inside] with x hx
    change 0 ≤ (vol L (q r) x - 1)^4 / (vol L (q r) x)^3
    exact div_nonneg (by positivity) (pow_nonneg (hr x hx).le _)
  have hf (s : ℝ) (hs : 0 < s) (hs' : s ≤ R) :
      ∀ᶠ r in 𝓝[<] t, ∀ x ∈ ball p s, x ∈ b.region → c / s^3 ≤ f r x := by
    obtain ⟨hsδ, hsC⟩ := (show s ≤ δ ∧ s ≤ 1 / 2 / C by
      simpa only [R, le_min_iff] using hs')
    filter_upwards [hg, Metric.tendsto_nhds.mp ht s hs] with r hr hq
    intro x hx hxB
    have hd : dist (q r,x) (a,p) < s := by
      rw [Prod.dist_eq]
      exact max_lt hq (mem_ball.mp hx)
    have hm := hl.dist_le_mul (q r,x) (hu (mem_ball.mpr (hd.trans_le hsδ)))
      (a,p) (mem_of_mem_nhds hU)
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at hm
    refine critical_density (hr x hxB) ?_ ((le_div_iff₀' hC).mp hsC)
    calc
      vol L (q r) x ≤ vol L (q r) x - vol L a p := (le_sub_self_iff _).mpr hzero
      _ ≤ _ := le_abs_self _
      _ ≤ _ := hm
      _ ≤ C * s := mul_le_mul (le_add_of_nonneg_right zero_le_one) hd.le dist_nonneg hC.le
  have hcost : 0 < c * (d / 2) := by unfold c; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (E / (c * (d / 2)))
  have hsum := critical_accumulation hd (show 0 ≤ c by unfold c; positivity) hb hi hf n R hR le_rfl
  obtain ⟨r, hr, hle, hlow⟩ := (hi.and (he.and hsum)).exists
  exact not_le_of_gt ((div_lt_iff₀ hcost).mp hn)
    (hlow.trans ((setIntegral_le_integral hr.1 hr.2).trans hle))

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.inner_radius
#print axioms Kasumi.FreeBoundary.Medium.Global.critical_shell
#print axioms Kasumi.FreeBoundary.Medium.Global.critical_density
#print axioms Kasumi.FreeBoundary.Medium.Global.critical_accumulation
#print axioms Kasumi.FreeBoundary.Medium.Global.thick_positive
