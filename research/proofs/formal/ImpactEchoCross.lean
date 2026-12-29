import ImpactEchoCut
import ImpactEchoSymmetry

/-! Full-release ordering and the second intersection of the mechanical
response curves. Neither the strength nor the EOS is fixed numerically. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {a b h z : ℝ}

def lower (a b h c z : ℝ) := c * ((b-a)/2) * ((a+b+1)*z^3/3 - h^2*z)

theorem lower_deriv (a b h c z : ℝ) :
    HasDerivAt (lower a b h c) (c * ((b-a)/2) * ((a+b+1)*z^2-h^2)) z := by
  apply ((((((hasDerivAt_id' z).pow 3).const_mul (a+b+1)).div_const 3).sub
    ((hasDerivAt_id' z).const_mul (h^2))).const_mul (c*((b-a)/2))).congr_deriv
  ring

theorem lower_pos (p : Range a b h) {c : ℝ} (hc : 0 < c) :
    0 < lower a b h c h := by
  have hf : 0 < a+b-2 := by linarith [p.first,p.order]
  have hp := p.width
  have hr := sub_pos.mpr p.order
  rw [lower,show (a+b+1)*h^3/3 - h^2*h = (a+b-2)*h^3/3 by ring]
  positivity

theorem endpoint (p : Range a b h) : 0 < gap a b h h := by
  obtain ⟨c,hc,hm⟩ := minorant p
  have hd (t) (ht : t ∈ Icc 0 h) :
      HasDerivAt (fun z => gap a b h z - gap a b h (-z) - lower a b h c z)
        ((density b h t - density a h t) + (density b h (-t) - density a h (-t)) -
          c*((b-a)/2)*((a+b+1)*t^2-h^2)) t := by
    obtain ⟨hu,hv⟩ := reflect_argument p ht
    apply (((gap_deriv p hu).sub ((gap_deriv p hv).comp t (hasDerivAt_id' t).neg)).sub
      (lower_deriv a b h c t)).congr_deriv
    ring
  have he := weakInc p.width.le hd (fun z hz => by
    have hi := Ioo_subset_Icc_self hz
    obtain ⟨hu,hv⟩ := reflect_argument p hi
    apply sub_nonneg.mpr
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (paired_lower p hi) hc.le).trans ?_
    rw [mul_add]
    exact add_le_add (hm _ hu) (hm _ hv))
  have e : lower a b h c 0 = 0 := by simp [lower]
  rw [neg_zero,sub_self,e,sub_zero,gap_start p,sub_zero,sub_nonneg] at he
  exact (lower_pos p hc).trans_le he

theorem early_negative (p : Range a b h) (hz : z ∈ Ioc (-h) h)
    (hn : ratio a b h z ≤ 0) : gap a b h z < 0 := by
  have hs : Icc (-h) z ⊆ Icc (-h) h := Icc_subset_Icc le_rfl hz.2
  have hq := inc hz.1 (fun x hx => (gap_deriv p (hs hx)).neg) (fun x hx => by
    have hi := (ratio_mono p (hs (Ioo_subset_Icc_self hx)) (Ioc_subset_Icc_self hz)
      hx.2).trans_le hn
    exact neg_pos.mpr (sub_neg.mpr (Real.exp_lt_exp.mpr (sub_neg.mp hi))))
  rw [gap_start p,neg_zero] at hq
  exact neg_pos.mp hq

theorem late_increasing (p : Range a b h) (hz : z ∈ Ioc (-h) h)
    (hg : 0 ≤ gap a b h z) {w : ℝ} (hw : w ∈ Ioc z h) : gap a b h z < gap a b h w := by
  have ht := lt_of_not_ge (fun hn => (not_lt.mpr hg) (early_negative p hz hn))
  have hs : Icc z w ⊆ Icc (-h) h := Icc_subset_Icc hz.1.le hw.2
  exact inc hw.1 (fun _ hx => gap_deriv p (hs hx)) (fun _ hx =>
    sub_pos.mpr (Real.exp_lt_exp.mpr (sub_pos.mp
      (ht.trans (ratio_mono p (Ioc_subset_Icc_self hz) (hs (Ioo_subset_Icc_self hx)) hx.1)))))

theorem crossing (p : Range a b h) :
    ∃ c ∈ Ioo 0 h, speed a h c = speed b h c ∧
      (∀ z ∈ Ioo (-h) c, speed b h z < speed a h z) ∧
      (∀ z ∈ Ioc c h, speed a h z < speed b h z) := by
  have hm := early_negative p (show (0:ℝ) ∈ Ioc (-h) h from
    ⟨neg_lt_zero.mpr p.width,p.width.le⟩) (neg_pos.mp (base p).1).le
  have hv := endpoint p
  have hs : Icc 0 h ⊆ Icc (-h) h := Icc_subset_Icc (mid_mem p).1 le_rfl
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc p.width.le ((gap_cont p).mono hs)
    (show (0:ℝ) ∈ Icc (gap a b h 0) (gap a b h h) from ⟨hm.le,hv.le⟩)
  have ht : c ∈ Ioo 0 h := ⟨lt_of_le_of_ne hc.1 (fun h => hm.ne (h ▸ he)),
    lt_of_le_of_ne hc.2 (fun h => hv.ne' (h ▸ he))⟩
  refine ⟨c,ht,(sub_eq_zero.mp he).symm,fun z hz => ?_,fun z hz => ?_⟩
  · have hz' : z ∈ Ioc (-h) h := ⟨hz.1,hz.2.le.trans hc.2⟩
    exact sub_neg.mp (show gap a b h z < 0 from lt_of_not_ge (fun h =>
      (not_lt.mpr (he.le.trans h)) (late_increasing p hz' h ⟨hz.2,hc.2⟩)))
  exact sub_pos.mp (he.symm.le.trans_lt (late_increasing p
    ⟨(neg_lt_zero.mpr p.width).trans ht.1,hc.2⟩ he.ge hz))

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.lower_deriv
#print axioms Kasumi.Impact.Echo.lower_pos
#print axioms Kasumi.Impact.Echo.endpoint
#print axioms Kasumi.Impact.Echo.early_negative
#print axioms Kasumi.Impact.Echo.late_increasing
#print axioms Kasumi.Impact.Echo.crossing
