import ImpactEchoResponse

/-! At the second intersection the gas densities are strictly ordered.
The normalized specific volume has derivative equal to the square of the
velocity slope. Subtracting the product of the velocity gap and the sum
of the slopes gives a strictly increasing difference up to the crossing. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

section Normalized
variable {a b g h z : ℝ}

/-- Specific volume divided by its value immediately after impact. -/
def specificVolume (g h z : ℝ) := (1-g*z) * density g h z ^ 2

theorem volume_formula (hg : 1 < g) (hh : 0 < h) (hz : 0 < 1-g*z) :
    specificVolume g h z = (((1-g*z)/(1+g*h))^(1/g))⁻¹ := by
  have gp := zero_lt_one.trans hg
  have hp : 0 < 1+g*h := by positivity
  rw [specificVolume,density,pow_two,←Real.exp_add,Real.rpow_def_of_pos (div_pos hz hp),
    ←Real.exp_neg,Real.log_div hz.ne' hp.ne']
  conv_lhs => lhs; rw [←Real.exp_log hz]
  rw [←Real.exp_add]
  congr 1
  unfold logSlope
  field_simp
  ring

theorem volume_initial (hg : 1 < g) (hh : 0 < h) : specificVolume g h (-h) = 1 := by
  have gp := zero_lt_one.trans hg
  have hp : 0 < 1+g*h := by positivity
  have he : 1-g*(-h) = 1+g*h := by ring
  rw [volume_formula hg hh (by rw [he]; exact hp),he,div_self hp.ne',Real.one_rpow,inv_one]

def curvature (g h z : ℝ) := density g h z * ((g+1)/(2*(1-g*z)))

theorem curvature_pos (h : ℝ) (hg : 1 < g) (hz : 0 < 1-g*z) :
    0 < curvature g h z :=
  mul_pos (Real.exp_pos _) (div_pos (add_pos (zero_lt_one.trans hg) zero_lt_one)
    (mul_pos zero_lt_two hz))

theorem slope_deriv (h : ℝ) (hg : 1 < g) (hz : 0 < 1-g*z) :
    HasDerivAt (density g h) (curvature g h z) z :=
  (log_deriv h hg hz).exp

theorem volume_deriv (h : ℝ) (hg : 1 < g) (hz : 0 < 1-g*z) :
    HasDerivAt (specificVolume g h) (density g h z ^ 2) z := by
  apply ((((hasDerivAt_id' z).const_mul g).const_sub 1).mul
    ((slope_deriv h hg hz).pow 2)).congr_deriv
  unfold curvature
  field_simp
  ring

def volumeRemainder (a b h z : ℝ) :=
  specificVolume b h z - specificVolume a h z - (density a h z + density b h z) * gap a b h z

theorem volume_remainder_deriv (p : Range a b h) (hz : z ∈ Icc (-h) h) :
    HasDerivAt (volumeRemainder a b h)
      (-(curvature a h z + curvature b h z) * gap a b h z) z := by
  obtain ⟨ha,hb,_⟩ := domain p hz
  have hg := p.first.trans p.order
  have hd := (slope_deriv h p.first ha).add (slope_deriv h hg hb)
  apply (((volume_deriv h hg hb).sub (volume_deriv h p.first ha)).sub
    (hd.mul (gap_deriv p hz))).congr_deriv
  ring

theorem slope_at_crossing (p : Range a b h) (hz : z ∈ Ioc (-h) h)
    (he : speed a h z = speed b h z) : density a h z < density b h z := by
  apply Real.exp_lt_exp.mpr
  exact sub_pos.mp (show 0 < ratio a b h z from lt_of_not_ge
    (fun hn => (early_negative p hz hn).ne (sub_eq_zero.mpr he.symm)))

theorem volume_at_crossing (p : Range a b h) (hz : z ∈ Ioc (-h) h)
    (he : speed a h z = speed b h z) : specificVolume a h z < specificVolume b h z := by
  have h0 : gap a b h z = 0 := sub_eq_zero.mpr he.symm
  have hs : Icc (-h) z ⊆ Icc (-h) h := Icc_subset_Icc le_rfl hz.2
  have hq := inc hz.1 (fun _ ht => volume_remainder_deriv p (hs ht)) (fun t ht => by
    obtain ⟨ha,hb,_⟩ := domain p (hs (Ioo_subset_Icc_self ht))
    have ht' : t ∈ Ioc (-h) h := ⟨ht.1,ht.2.le.trans hz.2⟩
    have hn : gap a b h t < 0 := lt_of_not_ge (fun hu =>
      (not_lt.mpr (h0.le.trans hu)) (late_increasing p ht' hu ⟨ht.2,hz.2⟩))
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (add_pos (curvature_pos h p.first ha)
      (curvature_pos h (p.first.trans p.order) hb))) hn)
  rw [volumeRemainder,volumeRemainder,gap_start p,h0,mul_zero,mul_zero,sub_zero,sub_zero,
    volume_initial p.first p.width,volume_initial (p.first.trans p.order) p.width,sub_self] at hq
  exact sub_pos.mp hq

end Normalized

variable {o : Shot} {a b : Fluid} (ha : Fits o a) (hb : Fits o b)

include ha in
theorem out_density (L : Load) {x : ℝ} (hs : (incident o a).star L = x) (hx : x < o.d) :
    ((incident o a).out L).ρ = o.ρ * o.r / specificVolume a.g.γ (halfWidth o) (coord o x) := by
  have hd : (incident o a).delta L < 0 := sub_neg.mpr (hs.trans_lt hx)
  have hp := ((incident o a).star_pos L).trans_eq hs
  have hg := zero_lt_one.trans a.g.exponent
  have hz := sub_pos.mpr ((mul_le_mul_of_nonneg_left (in_domain o hp.le hx.le).2 hg.le).trans_lt
    (admissible ha))
  rw [Incident.out,dif_pos hd,div_eq_mul_inv,volume_formula a.g.exponent (positive o) hz,inv_inv]
  change Fan.rhoStar (incident o a).post ((incident o a).star L-o.d) = _
  rw [hs,Fan.rhoStar,Fan.tau,state_ratio ha,post_density ha]
  rfl

include ha hb in
theorem density_strict (hg : a.g.γ < b.g.γ) (L : Load) (hm : L.Z o.d ≠ o.Z)
    (hs : (incident o a).star L = (incident o b).star L) :
    ((incident o b).out L).ρ < ((incident o a).out L).ρ := by
  let x := (incident o a).star L
  have hp : 0 < x := (incident o a).star_pos L
  have he : response o a x = response o b x := (star_equal L).mp hs
  have hx : x < o.d := by
    have hn : x ≠ o.d := fun h => hm (((incident o a).matched L).mp h |>.trans ha.Z)
    exact lt_of_le_of_ne (le_of_not_gt (fun h => (compression_strict ha hb hg h).ne he)) hn
  rw [rarefaction ha hp.le hx.le,rarefaction hb hp.le hx.le,add_right_inj,
    mul_right_inj' (scale_pos o).ne'] at he
  have hz : coord o x ∈ Ioc (-halfWidth o) (halfWidth o) :=
    ⟨(order o).lt_iff_lt.mp (by rw [coordinate,(limits o).1]; exact hx),(in_domain o hp.le hx.le).2⟩
  have p := shapes hb hg
  have ho := volume_at_crossing p hz he
  have hv : 0 < specificVolume a.g.γ (halfWidth o) (coord o x) :=
    mul_pos (domain p (Ioc_subset_Icc_self hz)).1 (sq_pos_of_pos (Real.exp_pos _))
  rw [out_density hb L hs.symm hx,out_density ha L rfl hx]
  exact div_lt_div_of_pos_left (mul_pos o.density (zero_lt_one.trans o.r_gt)) hv ho

include ha hb in
theorem density_identifies (L : Load) (hm : L.Z o.d ≠ o.Z)
    (hs : (incident o a).star L = (incident o b).star L)
    (hr : ((incident o a).out L).ρ = ((incident o b).out L).ρ) : a = b := by
  rcases lt_trichotomy a.g.γ b.g.γ with h|h|h
  · exact ((density_strict ha hb h L hm hs).ne hr.symm).elim
  · exact ha.unique hb h
  exact ((density_strict hb ha h L hm hs.symm).ne hr).elim

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.volume_formula
#print axioms Kasumi.Impact.Echo.volume_initial
#print axioms Kasumi.Impact.Echo.curvature_pos
#print axioms Kasumi.Impact.Echo.slope_deriv
#print axioms Kasumi.Impact.Echo.volume_deriv
#print axioms Kasumi.Impact.Echo.volume_remainder_deriv
#print axioms Kasumi.Impact.Echo.slope_at_crossing
#print axioms Kasumi.Impact.Echo.volume_at_crossing
#print axioms Kasumi.Impact.Echo.out_density
#print axioms Kasumi.Impact.Echo.density_strict
#print axioms Kasumi.Impact.Echo.density_identifies
