import ImpactEchoResponse
import ImpactEchoCross
import ImpactShot

/-! Realizing a prescribed blind fraction. Keep k = γ h fixed as h
tends to zero. The rescaled rarefaction speed extends to h = 0 and
has a strict interior minimum there whenever 1/2 < y = 1−2x < 1. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Real Set Filter Topology

def profile (y h k : ℝ) :=
  2 * √(1+k) / (k-h) * (1 - ((1-k*y)/(1+k))^((k-h)/(2*k)))

def rootSum (y k : ℝ) := √(1+k) + √(1-k*y)

variable {y k h c x : ℝ}

theorem profile_domain (hy : y ∈ Ioo (1/2:ℝ) 1) (hk : k ∈ Ioo (0:ℝ) 1) :
    0 < 1-k*y :=
  sub_pos.mpr ((mul_lt_of_lt_one_right hk.1 hy.2).trans hk.2)

theorem profile_speed (hy : y ∈ Ioo (1/2:ℝ) 1) (hk : k ∈ Ioo (0:ℝ) 1)
    (hh : 0 < h) (hl : h < k) :
    speed (k/h) h (h*y) = h * profile y h k := by
  have hr : k/h * (h*y) = k*y := by rw [←mul_assoc,div_mul_cancel₀ _ hh.ne']
  rw [speed_formula ((one_lt_div hh).mpr hl) hh (by rw [hr]; exact profile_domain hy hk),
    hr,div_mul_cancel₀ _ hh.ne',profile,
    show (k/h-1)/(2*(k/h)) = (k-h)/(2*k) by field_simp [hk.1.ne'],
    ←mul_assoc]
  congr 1
  rw [show k/h-1 = (k-h)/h by field_simp,div_div_eq_mul_div]
  ring

theorem profile_cont {H K : ℝ → ℝ} {t : ℝ}
    (hH : ContinuousAt H t) (hK : ContinuousAt K t)
    (hy : y ∈ Ioo (1/2:ℝ) 1) (hk : K t ∈ Ioo (0:ℝ) 1) (hl : H t < K t) :
    ContinuousAt (fun s => profile y (H s) (K s)) t := by
  have hp := add_pos zero_lt_one hk.1
  have hr := profile_domain hy hk
  have hw := sub_pos.mpr hl
  have hd := mul_pos zero_lt_two hk.1
  have hm : ContinuousAt (fun s => 1 + K s) t := continuousAt_const.add hK
  have hn : ContinuousAt (fun s => 1 - K s * y) t :=
    continuousAt_const.sub (hK.mul continuousAt_const)
  exact ((continuousAt_const.mul hm.sqrt).div (hK.sub hH) hw.ne').mul
    (continuousAt_const.sub ((hn.div hm hp.ne').rpow
      ((hK.sub hH).div (continuousAt_const.mul hK) hd.ne') (.inl (div_pos hr hp).ne')))

theorem profile_zero (hy : y ∈ Ioo (1/2:ℝ) 1) (hk : k ∈ Ioo (0:ℝ) 1) :
    profile y 0 k = 2*(1+y) / rootSum y k := by
  have hp := add_pos zero_lt_one hk.1
  have hr := profile_domain hy hk
  have hs := Real.sqrt_pos.mpr hp
  have hd := add_pos hs (Real.sqrt_pos.mpr hr)
  rw [profile,sub_zero,show k/(2*k) = 1/2 by field_simp [hk.1.ne']; ring,
    ←Real.sqrt_eq_rpow,Real.sqrt_div hr.le,rootSum]
  field_simp [hk.1.ne']
  linear_combination (2 * √(1+k)) * Real.sq_sqrt hp.le - (2 * √(1+k)) * Real.sq_sqrt hr.le

theorem root_balance (hy : y ∈ Ioo (1/2:ℝ) 1) (hk : k ∈ Ioo (0:ℝ) 1) :
    y * rootSum y k ^ 2 + (y * √(1+k) - √(1-k*y))^2 = (1+y)^2 := by
  unfold rootSum
  linear_combination (y+y^2) * Real.sq_sqrt (add_pos zero_lt_one hk.1).le +
    (1+y) * Real.sq_sqrt (profile_domain hy hk).le

theorem root_equality (hy : y ∈ Ioo (1/2:ℝ) 1) (hk : k ∈ Ioo (0:ℝ) 1) :
    y * √(1+k) - √(1-k*y) = 0 ↔ k = (1-y)/y := by
  have hp : 0 < y := by linarith [hy.1]
  rw [sub_eq_zero,←sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (add_pos zero_lt_one hk.1).le,Real.sq_sqrt (profile_domain hy hk).le,
    ←sub_eq_zero,show y^2*(1+k)-(1-k*y) = (y+1)*(k*y-(1-y)) by ring,mul_eq_zero,
    or_iff_right (add_pos hp zero_lt_one).ne',sub_eq_zero,eq_div_iff hp.ne']

theorem profile_min (hy : y ∈ Ioo (1/2:ℝ) 1) (hc : c ∈ Ioo (0:ℝ) 1)
    (he : c = (1-y)/y) (hk : k ∈ Ioo (0:ℝ) 1) (hne : k ≠ c) :
    profile y 0 c < profile y 0 k := by
  have hp : 0 < y := by linarith [hy.1]
  have ha := root_balance hy hc
  rw [(root_equality hy hc).mpr he,zero_pow (by decide : 2 ≠ 0),add_zero] at ha
  have hb := sq_pos_of_ne_zero (mt (root_equality hy hk).mp (hne ∘ (·.trans he.symm)))
  rw [profile_zero hy hc,profile_zero hy hk]
  have hr (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : 0 < rootSum y u :=
    add_pos (Real.sqrt_pos.mpr (add_pos zero_lt_one hu.1))
      (Real.sqrt_pos.mpr (profile_domain hy hu))
  apply div_lt_div_of_pos_left (by positivity) (hr k hk)
  apply (sq_lt_sq₀ (hr k hk).le (hr c hc).le).mp
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [ha,hb,root_balance hy hk]

theorem profile_bracket (hy : y ∈ Ioo (1/2:ℝ) 1) :
    ∃ a c b : ℝ, 0 < a ∧ a < c ∧ c < b ∧ b < 1 ∧
      profile y 0 c < profile y 0 a ∧ profile y 0 a < profile y 0 b := by
  have hp : 0 < y := by linarith [hy.1]
  let c := (1-y)/y
  have hc : c ∈ Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr hy.2) hp,
    (div_lt_one hp).mpr (by linarith [hy.1])⟩
  obtain ⟨b,hcb,hb⟩ := exists_between hc.2
  have hb' : b ∈ Ioo (0:ℝ) 1 := ⟨hc.1.trans hcb,hb⟩
  have hu : ContinuousAt (profile y 0) c :=
    profile_cont continuousAt_const continuousAt_id hy hc hc.1
  have hm : ∀ᶠ a in 𝓝[<] c, a ∈ Ioo (0:ℝ) c := Ioo_mem_nhdsLT hc.1
  have ht := hu.eventually_lt continuousAt_const (profile_min hy hc rfl hb' hcb.ne')
  obtain ⟨a,ha,hab⟩ := (hm.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨a,c,b,ha.1,ha.2,hcb,hb,
    profile_min hy hc rfl ⟨ha.1,ha.2.trans hc.2⟩ ha.2.ne,hab⟩

/-- The two exponents can be separated by a fixed factor as the
pressure rise goes to zero. -/
theorem profile_pair (hy : y ∈ Ioo (1/2:ℝ) 1) :
    ∃ a c : ℝ, 0 < a ∧ a < c ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∃ k : ℝ, h < a ∧ c < k ∧ k*(1+h) < 1 ∧
        speed (a/h) h (h*y) = speed (k/h) h (h*y) := by
  obtain ⟨a,c,b,ha,hac,hcb,hb,hca,hab⟩ := profile_bracket hy
  have ha' : a ∈ Ioo (0:ℝ) 1 := ⟨ha,hac.trans (hcb.trans hb)⟩
  have hc' : c ∈ Ioo (0:ℝ) 1 := ⟨ha.trans hac,hcb.trans hb⟩
  have hb' : b ∈ Ioo (0:ℝ) 1 := ⟨hc'.1.trans hcb,hb⟩
  have hc (k : ℝ) (hk : k ∈ Ioo (0:ℝ) 1) :
      ContinuousAt (fun h => profile y h k) 0 :=
    profile_cont continuousAt_id continuousAt_const hy hk hk.1
  have hu : ∀ᶠ h in 𝓝 (0:ℝ), b*(1+h) < 1 :=
    (show ContinuousAt (fun h => b*(1+h)) (0:ℝ) by fun_prop).eventually_lt
      continuousAt_const (by simpa using hb)
  have he := (eventually_lt_nhds ha).and (hu.and
    (((hc c hc').eventually_lt (hc a ha') hca).and
      ((hc a ha').eventually_lt (hc b hb') hab)))
  refine ⟨a,c,ha,hac,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with h hh ht
  change 0 < h at hh
  obtain ⟨hl,hd,h₁,h₂⟩ := ht
  have hv : ContinuousOn (profile y h) (Icc c b) := fun k hk =>
    (profile_cont continuousAt_const continuousAt_id hy (Icc_subset_Ioo hc'.1 hb hk)
      ((hl.trans hac).trans_le hk.1)).continuousWithinAt
  obtain ⟨k,hk,eq⟩ := intermediate_value_Ioo hcb.le hv
    (show profile y h a ∈ Ioo (profile y h c) (profile y h b) from ⟨h₁,h₂⟩)
  have hk' : k ∈ Ioo (0:ℝ) 1 := ⟨hc'.1.trans hk.1,hk.2.trans hb⟩
  refine ⟨k,hl,hk.1,(mul_lt_mul_of_pos_right hk.2 (add_pos zero_lt_one hh)).trans hd,?_⟩
  rw [profile_speed hy ha' hh hl,profile_speed hy hk' hh ((hl.trans hac).trans hk.1),eq]

/-- Lift the dimensionless collision to a common positive-pressure shot.
Here K−d/2 = 1 and both exponents lie strictly inside the admissible interval. -/
theorem profile_shot {u v : ℝ} (hx : x ∈ Ioo (0:ℝ) (1/4))
    (hh : 0 < h) (hu : h < u) (huv : u < v) (hv : v*(1+h) < 1)
    (he : speed (u/h) h (h*(1-2*x)) = speed (v/h) h (h*(1-2*x))) :
    ∃ o : Shot, ∃ a b : Fluid, o.d = 2*h ∧ o.p = h^2 ∧ o.K = 1+h ∧
      o.ρ = 1 ∧ o.e = 1 ∧ o.θ = 1 ∧ Fits o a ∧ Fits o b ∧
      a.g.γ = u/h ∧ b.g.γ = v/h ∧ response o a (x*o.d) = response o b (x*o.d) := by
  have hd := (mul_lt_mul_of_pos_right (hu.trans huv) (add_pos zero_lt_one hh)).trans hv
  let o : Shot := ⟨1,h^2,2*h,1+h,1,1,zero_lt_one,sq_nonneg _,mul_pos zero_lt_two hh,
    by linarith only [hd],zero_lt_one⟩
  have hG : v/h < o.G := by
    rw [Shot.G,lt_div_iff₀ o.mid_pos]
    change v/h * (h^2+2*h/2) < 1+h-2*h/2
    rw [show h^2+2*h/2 = h*(1+h) by ring,←mul_assoc,div_mul_cancel₀ _ hh.ne']
    linarith only [hv]
  have ha := o.open_allowed (show u/h ∈ Ioo 1 o.G from
    ⟨(one_lt_div hh).mpr hu,(div_lt_div_of_pos_right huv hh).trans hG⟩)
  have hb := o.open_allowed (show v/h ∈ Ioo 1 o.G from
    ⟨(one_lt_div hh).mpr (hu.trans huv),hG⟩)
  refine ⟨o,o.material _ ha,o.material _ hb,rfl,rfl,rfl,rfl,rfl,rfl,
    Shot.fits ha,Shot.fits hb,rfl,rfl,?_⟩
  have hm : modulus o = 1 := by
    change 1+h-2*h/2 = 1
    ring
  have hw : halfWidth o = h := by
    rw [halfWidth,hm,div_one]
    change 2*h/2 = h
    ring
  have hz : coord o (x*o.d) = h*(1-2*x) := by
    rw [coord,hm,hw,div_one]
    change h-x*(2*h) = _
    ring
  have hl := (mul_pos hx.1 o.rise).le
  have hr : x*o.d ≤ o.d := mul_le_of_le_one_left o.rise.le (by linarith [hx.2])
  rw [rarefaction (Shot.fits ha) hl hr,rarefaction (Shot.fits hb) hl hr,hw,hz]
  exact congrArg (fun s => o.piston + scale o * s) he

/-- For every sufficiently small prescribed rise d, even a pair with an
exponent ratio bounded away from one can have this blind fraction. -/
theorem realize_fraction_small (hx : x ∈ Ioo (0:ℝ) (1/4)) :
    ∃ δ r : ℝ, 0 < δ ∧ 1 < r ∧ ∀ d ∈ Ioo 0 δ,
      ∃ o : Shot, ∃ a b : Fluid, o.d = d ∧ o.p = (d/2)^2 ∧ o.K = 1+d/2 ∧
        0 < o.p ∧ Fits o a ∧ Fits o b ∧ r*a.g.γ < b.g.γ ∧
        response o a (x*o.d) = response o b (x*o.d) := by
  have hy : 1-2*x ∈ Ioo (1/2:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  obtain ⟨u,c,hu,huc,ht⟩ := profile_pair hy
  obtain ⟨ε,hε,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  refine ⟨2*ε,c/u,mul_pos zero_lt_two hε,(one_lt_div hu).mpr huc,fun d hd => ?_⟩
  have hw : d/2 ∈ Ioo 0 ε := ⟨half_pos hd.1,by linarith [hd.2]⟩
  obtain ⟨v,hl,hcv,hv,he⟩ := h hw
  obtain ⟨o,a,b,ho,hp,hK,_,_,_,ha,hb,hu',hv',he'⟩ :=
    profile_shot hx hw.1 hl (huc.trans hcv) hv he
  refine ⟨o,a,b,ho.trans (by ring),hp,hK,hp.symm ▸ sq_pos_of_pos hw.1,ha,hb,?_,he'⟩
  rw [hu',hv',←mul_div_assoc,div_mul_cancel₀ _ hu.ne']
  exact div_lt_div_of_pos_right hcv hw.1

theorem realize_fraction (hx : x ∈ Ioo (0:ℝ) (1/4)) :
    ∃ o : Shot, ∃ a b : Fluid, 0 < o.p ∧ Fits o a ∧ Fits o b ∧ a.g.γ < b.g.γ ∧
      response o a (x*o.d) = response o b (x*o.d) := by
  obtain ⟨δ,r,hδ,hr,h⟩ := realize_fraction_small hx
  obtain ⟨o,a,b,_,_,_,hp,ha,hb,hg,he⟩ := h (δ/2) ⟨half_pos hδ,half_lt_self hδ⟩
  exact ⟨o,a,b,hp,ha,hb,(lt_mul_of_one_lt_left (zero_lt_one.trans a.g.exponent) hr).trans hg,he⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.profile_domain
#print axioms Kasumi.Impact.Echo.profile_speed
#print axioms Kasumi.Impact.Echo.profile_cont
#print axioms Kasumi.Impact.Echo.profile_zero
#print axioms Kasumi.Impact.Echo.root_balance
#print axioms Kasumi.Impact.Echo.root_equality
#print axioms Kasumi.Impact.Echo.profile_min
#print axioms Kasumi.Impact.Echo.profile_bracket
#print axioms Kasumi.Impact.Echo.profile_pair
#print axioms Kasumi.Impact.Echo.profile_shot
#print axioms Kasumi.Impact.Echo.realize_fraction_small
#print axioms Kasumi.Impact.Echo.realize_fraction
