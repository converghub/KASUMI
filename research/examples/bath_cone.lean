import bath_heat

/-! The water solution on the domain of dependence of the initial
water layer. Trial fields need only satisfy the two ray equations,
with the relaxation rate determined by the global experiment. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory Kasumi.Antiplane Kasumi.Release

variable {d : Branch} {A : ℝ → ℝ} {β t y a e : ℝ} {u : Flow} {R L : Field}

theorem cone_ray (hβ : β ∈ slab) (h : PacketRun d β A u) (i : Idx)
    (ht : t ∈ slab) (ha : 0 ≤ a) (hb : a+t ≤ 1) {P Q : ℝ → ℝ}
    (hp : Continuous P) (hq : Continuous Q) (h₀ : P 0 = packet i a)
    (hd : ∀ s ∈ slab, HasDerivAt P (rateK β A packet u s * (Q s-P s)) s)
    (he : ∀ s ∈ Icc 0 t, |u i s (a+s)-P s| ≤ e ∧
      |u (flipRay i) s (1-(a+s))-Q s| ≤ e) :
    |u i t (a+t)-P t| ≤ t*(e/8) := by
  have hs : (0:ℝ) ∈ slab := ⟨le_rfl,zero_le_one⟩
  have hx : a ∈ slab := ⟨ha,by linarith only [hb,ht.1]⟩
  have ht' : 0+t ≤ 1 := by simpa using ht.2
  have hi := (ray_slice ((run_system h).cont i) hs hx ht' hb).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have hj : IntervalIntegrable (fun s => rateK β A packet u s * (Q s-P s)) volume 0 t :=
    ((h.solves.rate.mono (Icc_subset_Icc_right ht.2)).mul
      (hq.sub hp).continuousOn).intervalIntegrable_of_Icc ht.1
  have hk := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P)
    (fun s hst => hd s (by
      rw [uIcc_of_le ht.1] at hst
      exact ⟨hst.1,hst.2.trans ht.2⟩)) hj
  have hm := integral_error ht.1 hi hj (e := e/8) (by
    intro s hst
    obtain ⟨h₁,h₂⟩ := he s hst
    simp only [drive,source,zero_add,coeff,← mul_sub]
    rw [sub_sub_sub_comm,abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num) (rate_window hβ A packet u s).1)]
    have hu := (abs_sub _ _).trans (add_le_add h₂ h₁)
    linarith only [mul_le_mul (rate_window hβ A packet u s).2 hu
      (abs_nonneg _) (by norm_num)])
  rw [← (run_system h).along i 0 hs a hx t ht ht' hb,hk,h₀,h.initial i a hx,
    sub_zero,zero_add,sub_sub_sub_cancel_right] at hm
  exact hm

def ConeBound (u : Flow) (R L : Field) (e : ℝ) :=
  ∀ t ∈ slab, ∀ y ∈ Icc t (1-t),
    |u 2 t y-R t y| ≤ e ∧ |u 3 t (1-y)-L t y| ≤ e

theorem cone_bound (hβ : β ∈ slab) (h : PacketRun d β A u) (hR : Cts R) (hL : Cts L) :
    ∃ M : ℝ, 0 ≤ M ∧ ConeBound u R L M := by
  have hc : IsCompact (slab ×ˢ slab) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨m,hm⟩ := hc.exists_bound_of_continuousOn hR.continuousOn
  obtain ⟨n,hn⟩ := hc.exists_bound_of_continuousOn hL.continuousOn
  have hu := solution_bound (mix_range d) hβ (packet_fits _) h
  refine ⟨1+max |m| |n|,by positivity,?_⟩
  intro t ht y hy
  have hy' : y ∈ slab := ⟨ht.1.trans hy.1,hy.2.trans (sub_le_self _ ht.1)⟩
  have hp : |R t y| ≤ m := by
    simpa only [Real.norm_eq_abs] using hm (t,y) ⟨ht,hy'⟩
  have hq : |L t y| ≤ n := by
    simpa only [Real.norm_eq_abs] using hn (t,y) ⟨ht,hy'⟩
  exact ⟨(abs_sub _ _).trans (add_le_add (hu 2 t ht y hy')
      ((hp.trans (le_abs_self _)).trans (le_max_left _ _))),
    (abs_sub _ _).trans (add_le_add (hu 3 t ht (1-y)
      ⟨sub_nonneg.mpr hy'.2,sub_le_self _ hy'.1⟩)
      ((hq.trans (le_abs_self _)).trans (le_max_right _ _)))⟩

theorem cone_shrink (hβ : β ∈ slab) (h : PacketRun d β A u)
    (hR : Cts R) (hL : Cts L) (r0 : ∀ y, R 0 y = pulse y) (l0 : ∀ y, L 0 y = pulse y)
    (r : ∀ y : ℝ, ∀ s ∈ slab, HasDerivAt (fun z => R z (y+z))
      (rateK β A packet u s * (L s (y+s)-R s (y+s))) s)
    (l : ∀ y : ℝ, ∀ s ∈ slab, HasDerivAt (fun z => L z (y-z))
      (rateK β A packet u s * (R s (y-s)-L s (y-s))) s)
    (he : 0 ≤ e) (hE : ConeBound u R L e) : ConeBound u R L (e/2) := by
  intro t ht y hy
  have hm : t*(e/8) ≤ e/2 := by
    linarith only [mul_le_of_le_one_left (show 0 ≤ e/8 by positivity) ht.2,he]
  have hs {s : ℝ} (hh : s ∈ Icc 0 t) : s ∈ slab := ⟨hh.1,hh.2.trans ht.2⟩
  have hy₁ := hy.1
  have hy₂ := hy.2
  have ht₀ := ht.1
  constructor
  · have hd := cone_ray (a := y-t) hβ h 2 ht (sub_nonneg.mpr hy₁) (by linarith)
      (P := fun s => R s (y-t+s)) (Q := fun s => L s (y-t+s))
      (hR.comp (continuous_id.prodMk (continuous_const.add continuous_id)))
      (hL.comp (continuous_id.prodMk (continuous_const.add continuous_id)))
      (by simpa only [add_zero] using (show R 0 (y-t) = packet 2 (y-t) from r0 (y-t))) (r (y-t)) (e := e) (by
        intro s hst
        exact hE _ (hs hst) (y-t+s) ⟨by linarith,by linarith only [hy₂,hst.2]⟩)
    simpa only [sub_add_cancel] using hd.trans hm
  · have hd := cone_ray (a := 1-y-t) hβ h 3 ht (by linarith) (by linarith)
      (P := fun s => L s (y+t-s)) (Q := fun s => R s (y+t-s))
      (hL.comp (continuous_id.prodMk (continuous_const.sub continuous_id)))
      (hR.comp (continuous_id.prodMk (continuous_const.sub continuous_id)))
      (by
        simp only [sub_zero,l0]
        change pulse (y+t) = pulse (1-y-t)
        unfold pulse
        ring) (l (y+t)) (e := e) (by
        intro s hst
        have hp := hE _ (hs hst) (y+t-s)
          ⟨by linarith only [hy₁,hst.2],by linarith only [hy₂]⟩
        rw [show 1-y-t+s=1-(y+t-s) by ring,sub_sub_cancel]
        exact ⟨hp.2,hp.1⟩)
    simpa only [sub_add_cancel,add_sub_cancel_right] using hd.trans hm

theorem water_local (hβ : β ∈ slab) (h : PacketRun d β A u)
    (hR : Cts R) (hL : Cts L) (r0 : ∀ y, R 0 y = pulse y) (l0 : ∀ y, L 0 y = pulse y)
    (r : ∀ y : ℝ, ∀ s ∈ slab, HasDerivAt (fun z => R z (y+z))
      (rateK β A packet u s * (L s (y+s)-R s (y+s))) s)
    (l : ∀ y : ℝ, ∀ s ∈ slab, HasDerivAt (fun z => L z (y-z))
      (rateK β A packet u s * (R s (y-s)-L s (y-s))) s)
    (ht : t ∈ slab) (hy : y ∈ Icc t (1-t)) :
    u 2 t y = R t y ∧ u 3 t (1-y) = L t y := by
  obtain ⟨M,hM,h₀⟩ := cone_bound hβ h hR hL
  have hh (n : ℕ) : ConeBound u R L (M*(1/2)^n) := by
    induction n with
    | zero => simpa only [pow_zero,mul_one] using h₀
    | succ n ih =>
      rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
      exact cone_shrink hβ h hR hL r0 l0 r l (by positivity) ih
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul M
  rw [mul_zero] at hl
  constructor
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' hl (fun n => (hh n _ ht _ hy).1)))
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' hl (fun n => (hh n _ ht _ hy).2)))

end Kasumi.Bath
end
#print axioms Kasumi.Bath.cone_ray
#print axioms Kasumi.Bath.cone_bound
#print axioms Kasumi.Bath.cone_shrink
#print axioms Kasumi.Bath.water_local
