import ImpactFoldSpectrum

/-! For a single calibration the set of ambiguous pressure levels
over densities of the receiver is a nonempty open interval. Over
all calibrations the union in fractional units has endpoints 0 and 1/4. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {x y z : ℝ}

theorem range_connected (o : Shot) : OrdConnected (criticalSet o) := by
  constructor
  intro x hx y hy z hz
  rcases hz.1.eq_or_lt with he|h₁
  · rwa [←he]
  rcases hz.2.eq_or_lt with he|h₂
  · rwa [he]
  have hl := (spectrum o hx).1.trans h₁
  have hu := (h₂.trans (spectrum o hy).2).trans (show o.d/4 < o.d by linarith [o.rise])
  obtain ⟨a,ha,_,ea⟩ := hx
  obtain ⟨c,hc,hc',ec⟩ := hy
  have h : a.g.γ < c.g.γ := by
    rcases lt_trichotomy a.g.γ c.g.γ with k|k|k
    · exact k
    · have e := ha.unique hc k
      subst c
      exact ((h₁.trans h₂).ne (ea.symm.trans ec)).elim
    exact ((h₁.trans h₂).asymm (ec.symm.trans_lt ((critical_order hc ha k).trans_eq ea))).elim
  have hv : ContinuousOn (traceSlope o z) (Icc a.g.γ c.g.γ) := by
    intro g hg
    have hm : g ∈ o.allowed := filled ha hc (by rwa [uIcc_of_le h.le])
    exact ((tilt_smooth (regime (Shot.fits hm)) (in_domain o hl.le hu.le).2).const_mul
      (scale o)).continuousAt.continuousWithinAt
  have hp := (trace_sign ha hl.le hu).1.mpr (ea.trans_lt h₁)
  have hn := (trace_sign hc hl.le hu).2.2.mpr (h₂.trans_eq ec.symm)
  obtain ⟨g,hg,he⟩ := intermediate_value_Icc h.le hv
    (show (0:ℝ) ∈ Icc _ _ from ⟨hp.le,hn.le⟩)
  have hm : g ∈ o.allowed := filled ha hc (by rwa [uIcc_of_le h.le])
  have hb := Shot.fits hm
  exact ⟨_,hb,hg.2.trans_lt hc',(trace_sign hb hl.le hu).2.1.mp he⟩

theorem range_open (o : Shot) : IsOpen (criticalSet o) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨b,hb,ht,rfl⟩
  obtain ⟨x,hx,hbx⟩ := exists_between b.g.exponent
  obtain ⟨z,hbz,hz⟩ := exists_between ht
  have ha := Shot.fits (o.open_allowed ⟨hx,hbx.trans ht⟩)
  have hc := Shot.fits (o.open_allowed ⟨b.g.exponent.trans hbz,hz⟩)
  have h₁ := critical_order ha hb hbx
  have h₂ := critical_order hb hc hbz
  exact Filter.mem_of_superset (Icc_mem_nhds h₁ h₂)
    ((range_connected o).out ⟨_,ha,hbx.trans ht,rfl⟩ ⟨_,hc,hz,rfl⟩)

theorem range_nonempty (o : Shot) : (criticalSet o).Nonempty := by
  obtain ⟨x,hl,hr⟩ := exists_between o.G_gt
  have h := Shot.fits (o.open_allowed ⟨hl,hr⟩)
  exact ⟨_,_,h,hr,rfl⟩

theorem fold_range : {r : ℝ | ∃ o : Shot, 0 < o.p ∧ r*o.d ∈ criticalSet o} = Ioo 0 (1/4) := by
  ext r
  constructor
  · rintro ⟨o,_,h⟩
    obtain ⟨l,u⟩ := spectrum o h
    exact ⟨pos_of_mul_pos_left l o.rise.le,lt_of_mul_lt_mul_right
      (by linarith only [u] : r*o.d < (1/4)*o.d) o.rise.le⟩
  intro h
  obtain ⟨o,a,b,hp,ha,hb,hg,he⟩ := realize_fraction h
  have hd := mul_lt_of_lt_one_left o.rise (by linarith only [h.2] : r < 1)
  exact ⟨o,hp,(fold_iff (mul_pos h.1 o.rise).le hd).mp ⟨_,a,b,ha,hb,hg,he,rfl⟩⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.range_connected
#print axioms Kasumi.Impact.Echo.range_open
#print axioms Kasumi.Impact.Echo.range_nonempty
#print axioms Kasumi.Impact.Echo.fold_range
