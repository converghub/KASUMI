import ImpactFoldLaw

/-! The square-root scale is sharp at a fold. The smooth fixed-pressure
response has zero first derivative there. One mean-value argument and
an elementary local slope bound suffice for the converse estimate. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Real Set Filter Topology

variable {o : Shot} {L : Load} {a b : Fluid} {x g : ℝ}

theorem tilt_smooth {h t : ℝ} (p : Regime h g) (ht : t ≤ h) :
    DifferentiableAt ℝ (fun j => tilt j h t) g := by
  have hg := (bounds p).1
  have hp := (bounds p).2.1
  have hz := at_pressure p ht
  have hr := sub_pos.mpr p.lower
  have hk := Real.sqrt_pos.mpr hp
  have hf : DifferentiableAt ℝ (fun j => density j h t) g :=
    (sensitivity_formula p ht).exp.differentiableAt
  have hv := (tilt_formula p ht).differentiableAt
  have i := (hasDerivAt_id' g).differentiableAt
  have c (t : ℝ) := (hasDerivAt_const g t).differentiableAt
  have l := (i.mul (c h)).const_add 1
  have r := (c 1).sub (i.mul (c t))
  have hs : DifferentiableAt ℝ (fun j => sensitivity j h t) g :=
    ((((c h).div l hp.ne').add ((c t).div r hz.ne')).div ((c 2).mul i)
      (mul_pos zero_lt_two hg).ne' |>.sub
        (((l.log hp.ne').sub (r.log hz.ne')).div ((c 2).mul (i.pow 2))
          (mul_pos zero_lt_two (sq_pos_of_pos hg)).ne')).add
      ((c t).div ((c 2).mul r) (mul_pos zero_lt_two hz).ne')
  have H := (c h).div ((c 2).mul (l.sqrt hp.ne')) (mul_pos zero_lt_two hk).ne'
  exact (((c 2).div (i.sub (c 1)) hr.ne').mul
    ((H.add ((c t).mul hf)).sub (r.mul (hf.mul hs)))).sub (hv.div (i.sub (c 1)) hr.ne')

theorem slope_bound {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f g) (h : f g = 0) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ u, |u-g| < δ → |f u| ≤ C * |u-g| := by
  let C := |deriv f g|+1
  have hn := (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).abs
  have k : ∀ᶠ u in 𝓝[≠] g, |slope f g u| < C :=
    hn.eventually (gt_mem_nhds (lt_add_one _))
  have hl : ∀ᶠ u in 𝓝 g, |f u| ≤ C * |u-g| := by
    rw [eventually_nhdsWithin_iff] at k
    filter_upwards [k] with u hu
    by_cases e : u = g
    · simp [e,h]
    have he := hu e
    rw [slope_def_field,h,sub_zero,abs_div,div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr e))] at he
    exact he.le
  obtain ⟨δ,hδ,hp⟩ := Metric.eventually_nhds_iff.mp hl
  exact ⟨C,δ,add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos,hδ,
    fun _ e => hp (by rwa [Real.dist_eq])⟩

theorem filled (ha : Fits o a) (hb : Fits o b) {t : ℝ}
    (ht : t ∈ uIcc a.g.γ b.g.γ) : t ∈ o.allowed := by
  rcases le_total a.g.γ b.g.γ with h|h
  · rw [uIcc_of_le h] at ht
    exact ⟨a.g.exponent.trans_le ht.1,ht.2.trans hb.allowed.2.1,
      fun hv => ht.2.trans_lt (hb.allowed.2.2 hv)⟩
  rw [uIcc_of_ge h] at ht
  exact ⟨b.g.exponent.trans_le ht.1,ht.2.trans ha.allowed.2.1,
    fun hv => ht.2.trans_lt (ha.allowed.2.2 hv)⟩

theorem mean_change {f f' : ℝ → ℝ} {s t : ℝ}
    (hd : ∀ u ∈ uIcc s t, HasDerivAt f (f' u) u) :
    ∃ u ∈ uIcc s t, f t - f s = f' u * (t-s) := by
  have k (a b : ℝ) (h : a < b) (hi : uIcc s t = Icc a b) :
      ∃ u ∈ uIcc s t, f b - f a = f' u * (b-a) := by
    rw [hi] at hd ⊢
    obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => hd r (Ioo_subset_Icc_self hr))
    exact ⟨u,Ioo_subset_Icc_self hu,((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩
  rcases lt_trichotomy s t with he|rfl|he
  · exact k s t he (uIcc_of_le he.le)
  · exact ⟨_,left_mem_uIcc,by simp⟩
  obtain ⟨u,hu,h⟩ := k t s he (uIcc_of_ge he.le)
  exact ⟨u,hu,by linarith only [h]⟩

theorem trace_upper (ha : Fits o a) (hx : 0 ≤ x) (hd : x < o.d)
    (hz : traceSlope o x a.g.γ = 0) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ b, Fits o b → |b.g.γ-a.g.γ| < δ →
      |response o b x - response o a x| ≤ C * (b.g.γ-a.g.γ)^2 := by
  have hv : DifferentiableAt ℝ (traceSlope o x) a.g.γ :=
    (tilt_smooth (regime ha) (in_domain o hx hd.le).2).const_mul (scale o)
  obtain ⟨C,δ,hC,hδ,h⟩ := slope_bound hv hz
  refine ⟨C,δ,hC,hδ,fun b hb hg => ?_⟩
  obtain ⟨u,hu,e⟩ := mean_change (s := a.g.γ) (t := b.g.γ)
    (fun t ht => trace_deriv (filled ha hb ht) hx hd.le)
  have hi : |u-a.g.γ| ≤ |b.g.γ-a.g.γ| := by
    rcases le_total a.g.γ b.g.γ with he|he
    · rw [uIcc_of_le he] at hu
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1),abs_of_nonneg (sub_nonneg.mpr he)]
      exact sub_le_sub_right hu.2 _
    rw [uIcc_of_ge he] at hu
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2),abs_of_nonpos (sub_nonpos.mpr he)]
    exact neg_le_neg (sub_le_sub_right hu.1 _)
  rw [←trace_eq hb hx hd.le,←trace_eq ha hx hd.le,e,abs_mul,←sq_abs,sq,←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((h u (hi.trans_lt hg)).trans
    (mul_le_mul_of_nonneg_left hi hC.le)) (abs_nonneg _)

theorem compare_pressure (ha : Fits o a) (hb : Fits o b) (hs : L.Z o.d < o.Z) :
    |signal o L b - signal o L a| ≤ 2*L.Z o.d *
      |response o b (signal o L a) - response o a (signal o L a)| := by
  have hx := ((incident o a).star_pos L).le
  have hy := ((incident o b).star_pos L).le
  let x := signal o L a
  have hv : response o a x = L.v x := ((transmitted L hx).mp rfl).symm
  have hj : (incident o b).residual L x = response o a x - response o b x := by
    rw [hv,response,Incident.residual,show (incident o b).d = o.d from rfl]
    ring
  have hp := L.absolute hx hy
  have hZ := L.Z_mono (max_le (soft_rise ha hs).le (soft_rise hb hs).le)
  rw [abs_sub_comm,abs_sub_comm (response o b _),←hj]
  exact hp.trans (mul_le_mul (mul_le_mul_of_nonneg_left hZ zero_le_two)
    ((incident o b).velocity_error L hx) (abs_nonneg _)
    (mul_nonneg zero_le_two (L.Z_pos o.rise.le).le))

theorem fold_order (ha : Fits o a) (hs : signal o L a = critical ha) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ b, Fits o b → |b.g.γ-a.g.γ| < δ →
      softGain o L * (b.g.γ-a.g.γ)^2 ≤ signal o L b - signal o L a ∧
      signal o L b - signal o L a ≤ C * (b.g.γ-a.g.γ)^2 := by
  have k := at_fold ha hs
  obtain ⟨C,δ,hC,hδ,h⟩ := trace_upper ha ((incident o a).star_pos L).le
    (soft_rise ha k.1) k.2.1
  have ht := mul_pos zero_lt_two (L.Z_pos o.rise.le)
  refine ⟨2*L.Z o.d*C,δ,mul_pos ht hC,hδ,fun b hb hg => ⟨k.2.2.1 b hb,?_⟩⟩
  rw [mul_assoc]
  exact (le_abs_self _).trans ((compare_pressure ha hb k.1).trans
    (mul_le_mul_of_nonneg_left (h b hb hg) ht.le))

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.tilt_smooth
#print axioms Kasumi.Impact.Echo.slope_bound
#print axioms Kasumi.Impact.Echo.filled
#print axioms Kasumi.Impact.Echo.mean_change
#print axioms Kasumi.Impact.Echo.trace_upper
#print axioms Kasumi.Impact.Echo.compare_pressure
#print axioms Kasumi.Impact.Echo.fold_order
