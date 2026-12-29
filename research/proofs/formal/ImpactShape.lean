import ImpactHeat
import ImpactCaloric

/-! Normalized caloric flux at fixed compression r. Differentiating twice
in r leaves a kernel closed under arbitrary forward differences in g. -/
noncomputable section
namespace Kasumi.Impact.Shape
open Real Set Filter
open scoped Topology

variable {g r : ℝ}

def F (g r : ℝ) : ℝ :=
  ((g+1)*r-(g-1)-((g+1)-(g-1)*r)*r^g)/(g*(g-1))

theorem flux (a : Fluid) {d : ℝ} (hd : 0 < d) :
    a.heat d = a.s d * a.K d / (2 * (a.r d)^2) * F a.g.γ (a.r d) := by
  have hr := a.r_pos hd.le
  have hg := zero_lt_one.trans a.g.exponent
  have hg' := sub_pos.mpr a.g.exponent
  have hv : a.s d - a.v d = a.s d / a.r d :=
    (eq_div_iff hr.ne').mpr (by rw [mul_comm,a.mass hd.le])
  have hm := Caloric.compression a hd.le
  have hk : a.K d = a.g.γ * a.P + (a.g.γ+1)/2 * d := rfl
  have hp : a.K d * ((a.g.γ+1)-(a.g.γ-1)*a.r d) = 2 * a.r d * a.g.γ * a.P := by
    linear_combination -(a.g.γ+1)*hm + 2*a.r d*hk
  have hq : a.K d * ((a.g.γ+1)*a.r d-(a.g.γ-1)) = 2 * a.r d * a.g.γ * (a.P+d) := by
    linear_combination (a.g.γ-1)*hm + 2*a.r d*hk
  rw [a.formula hd.le,hv,F]
  field_simp
  linear_combination a.s d * a.r d * (a.g.γ-1) * (a.r d ^ a.g.γ * hp - hq)

def Fr (g r : ℝ) : ℝ :=
  ((g+1) + (g-1)*r^g - ((g+1)-(g-1)*r)*(g*r^(g-1)))/(g*(g-1))

def Frr (g r : ℝ) : ℝ := (g+1)*(r-1)*r^(g-2)

theorem one (g : ℝ) : F g 1 = 0 := by
  simp only [F,Real.one_rpow,mul_one,sub_self,zero_div]

theorem slope_one (g : ℝ) : Fr g 1 = 0 := by
  simp only [Fr,Real.one_rpow,mul_one]
  ring

theorem power_deriv (g : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => x^g) (g*r^(g-1)) r := by
  have h := ((Real.hasDerivAt_log hr.ne').mul_const g).exp
  rw [←Real.rpow_def_of_pos hr,show r^g*(r⁻¹*g) = g*r^(g-1) by
    rw [Real.rpow_sub_one hr.ne',div_eq_mul_inv]; ring] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx using Real.rpow_def_of_pos hx g

theorem first (g : ℝ) (hr : 0 < r) : HasDerivAt (F g) (Fr g r) r := by
  have h := hasDerivAt_id' r
  convert ((((h.const_mul (g+1)).sub_const (g-1)).sub
    (((h.const_mul (g-1)).const_sub (g+1)).mul (power_deriv g hr))).div_const
      (g*(g-1))) using 1
  unfold Fr
  ring

theorem deriv_one (g : ℝ) : deriv (F g) 1 = 0 :=
  (first g zero_lt_one).deriv.trans (slope_one g)

theorem second (hg : 1 < g) (hr : 0 < r) : HasDerivAt (Fr g) (Frr g r) r := by
  have h := hasDerivAt_id' r
  convert ((((power_deriv g hr).const_mul (g-1)).const_add (g+1)).sub
    (((h.const_mul (g-1)).const_sub (g+1)).mul
      ((power_deriv (g-1) hr).const_mul g)) |>.div_const (g*(g-1))) using 1
  rw [Frr,show g-1-1 = g-2 by ring, show r^(g-1) = r^(g-2)*r by
    rw [←Real.rpow_add_one hr.ne',show g-2+1 = g-1 by ring]]
  have h₁ := zero_lt_one.trans hg
  have h₂ := sub_pos.mpr hg
  field_simp
  ring

theorem curvature (hg : 1 < g) (hr : 0 < r) :
    deriv (deriv (F g)) r = (g+1)*(r-1)*r^(g-2) := by
  apply HasDerivAt.deriv
  apply (second hg hr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx using (first g hx).deriv

/-- Iterated forward differences in the exponent. The empty list gives
the original function and the step lengths may vary independently. -/
def diffs (hs : List ℝ) (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  hs.foldr (fun h u x t => u (x+h) t - u x t) f

theorem diffs_cons (h : ℝ) (hs : List ℝ) (f : ℝ → ℝ → ℝ) (g r : ℝ) :
    diffs (h :: hs) f g r = diffs hs f (g+h) r - diffs hs f g r := rfl

theorem diffs_zero (hs : List ℝ) {f : ℝ → ℝ → ℝ} (hf : ∀ x, f x 1 = 0) (g : ℝ) :
    diffs hs f g 1 = 0 := by
  induction hs generalizing g with
  | nil => exact hf g
  | cons h hs ih => rw [diffs_cons,ih,ih,sub_self]

theorem diffs_deriv {hs : List ℝ} (hh : ∀ h ∈ hs, 0 < h) (hg : 1 < g)
    {f d : ℝ → ℝ → ℝ} (hd : ∀ x, 1 < x → HasDerivAt (f x) (d x r) r) :
    HasDerivAt (diffs hs f g) (diffs hs d g r) r := by
  induction hs generalizing g with
  | nil => exact hd g hg
  | cons h hs ih =>
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hh
    exact (ih ht (hg.trans (lt_add_of_pos_right g hp))).sub (ih ht hg)

/-- Every mixed difference of the radial curvature is again an affine
factor with positive slope times the same exponential in g. -/
theorem kernel {hs : List ℝ} (hh : ∀ h ∈ hs, 0 < h) (hr : 1 < r) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ x, diffs hs Frr x r = (A*x+B)*r^(x-2) := by
  induction hs with
  | nil =>
    refine ⟨r-1,r-1,sub_pos.mpr hr,sub_nonneg.mpr hr.le,fun x => ?_⟩
    change (x+1)*(r-1)*r^(x-2) = _
    ring
  | cons h hs ih =>
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hh
    obtain ⟨A,B,hA,hB,hk⟩ := ih ht
    have hw := sub_pos.mpr (Real.one_lt_rpow hr hp)
    have hq := Real.rpow_pos_of_pos (zero_lt_one.trans hr) h
    refine ⟨A*(r^h-1),B*(r^h-1)+A*h*r^h,mul_pos hA hw,by positivity,fun x => ?_⟩
    rw [diffs_cons,hk,hk,show x+h-2 = x-2+h by ring,Real.rpow_add (zero_lt_one.trans hr)]
    ring

theorem kernel_convex {hs : List ℝ} (hh : ∀ h ∈ hs, 0 < h) (hr : 1 < r) :
    StrictConvexOn ℝ (Ioi 1) (fun g => diffs hs Frr g r) := by
  obtain ⟨A,B,hA,hB,hk⟩ := kernel hh hr
  have tan (t x : ℝ) (hx : 1 < x) (hne : x ≠ t) :
      diffs hs Frr t r + (A+(A*t+B)*log r)*r^(t-2)*(x-t) < diffs hs Frr x r := by
    have h := zero_lt_one.trans hr
    have he := Real.rpow_pos_of_pos h (t-2)
    have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (log r * (x-t))) he.le
    rw [←Real.rpow_def_of_pos h,←Real.rpow_add h,show t-2+(x-t) = x-2 by ring] at hl
    have ha : 0 < A*x+B := add_pos_of_pos_of_nonneg (mul_pos hA (zero_lt_one.trans hx)) hB
    have hp := mul_pos (mul_pos (mul_pos hA (log_pos hr)) he)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    rw [hk,hk]
    linear_combination (mul_le_mul_of_nonneg_left hl ha.le) + hp
  apply strictConvexOn_of_slope_strict_mono_adjacent (convex_Ioi _)
  intro x y z hx hz hxy hyz
  apply lt_trans (b := (A+(A*y+B)*log r)*r^(y-2))
  · rw [div_lt_iff₀ (sub_pos.mpr hxy)]
    linear_combination tan y x hx hxy.ne
  · rw [lt_div_iff₀ (sub_pos.mpr hyz)]
    linear_combination tan y z hz hyz.ne'

/-- Only the open interval needs a positive derivative. -/
theorem rise {f d : ℝ → ℝ} (h₀ : f 1 = 0)
    (hd : ∀ t, 0 < t → HasDerivAt f (d t) t)
    (hp : ∀ t, 1 < t → 0 < d t) (hr : 1 < r) : 0 < f r := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f d hr
    (fun t ht => (hd t (zero_lt_one.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (zero_lt_one.trans ht.1))
  have h := hp x hx.1
  rwa [he,h₀,sub_zero,lt_div_iff₀ (sub_pos.mpr hr),zero_mul] at h

/-- Every mixed forward difference is strictly positive, including
order zero. No common step or restriction on the shifted exponents. -/
theorem diffs_pos {hs : List ℝ} (hh : ∀ h ∈ hs, 0 < h) (hg : 1 < g) (hr : 1 < r) :
    0 < diffs hs F g r := by
  refine rise (diffs_zero hs one g) (d := diffs hs Fr g)
    (fun _ ht => diffs_deriv hh hg (fun x _ => first x ht)) ?_ hr
  intro t ht
  refine rise (diffs_zero hs slope_one g) (d := diffs hs Frr g)
    (fun _ hx => diffs_deriv hh hg (fun _ hy => second hy hx)) ?_ ht
  intro x hx
  obtain ⟨A,B,hA,hB,hk⟩ := kernel hh hx
  rw [hk]
  exact mul_pos (add_pos_of_pos_of_nonneg (mul_pos hA (zero_lt_one.trans hg)) hB)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)

theorem convex_lift {f d : ℝ → ℝ → ℝ} (h₀ : ∀ x, f x 1 = 0)
    (hd : ∀ x, 1 < x → ∀ t, 0 < t → HasDerivAt (f x) (d x t) t)
    (hc : ∀ t, 1 < t → StrictConvexOn ℝ (Ioi 1) (fun x => d x t)) (hr : 1 < r) :
    StrictConvexOn ℝ (Ioi 1) (fun x => f x r) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hz := (convex_Ioi (𝕜 := ℝ) (1:ℝ)) hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hz ⊢
  apply sub_pos.mp
  refine rise (f := fun t => a*f x t + b*f y t - f (a*x+b*y) t)
    (d := fun t => a*d x t + b*d y t - d (a*x+b*y) t) (by simp [h₀]) ?_ ?_ hr
  · intro t ht
    exact (((hd x hx t ht).const_mul a).add
      ((hd y hy t ht).const_mul b)).sub (hd _ hz t ht)
  · intro t ht
    exact sub_pos.mpr ((hc t ht).2 hx hy hxy ha hb hab)

theorem diffs_convex {hs : List ℝ} (hh : ∀ h ∈ hs, 0 < h) (hr : 1 < r) :
    StrictConvexOn ℝ (Ioi 1) (fun g => diffs hs F g r) := by
  refine convex_lift (diffs_zero hs one) (d := diffs hs Fr)
    (fun _ hg _ ht => diffs_deriv hh hg (fun x _ => first x ht)) ?_ hr
  intro t ht
  exact convex_lift (diffs_zero hs slope_one) (d := diffs hs Frr)
    (fun _ hg _ hx => diffs_deriv hh hg (fun _ hy => second hy hx))
    (fun _ hx => kernel_convex hh hx) ht

theorem strictConvex (hr : 1 < r) :
    StrictConvexOn ℝ (Ioi 1) (fun g => F g r) :=
  diffs_convex (hs := []) (by simp) hr

theorem diffs_strictMono {hs : List ℝ} (hh : ∀ h ∈ hs, 0 < h) (hr : 1 < r) :
    StrictMonoOn (fun g => diffs hs F g r) (Ioi 1) := by
  intro x hx y _ hxy
  have h := diffs_pos (hs := (y-x) :: hs) (List.forall_mem_cons.mpr ⟨sub_pos.mpr hxy,hh⟩) hx hr
  rw [diffs_cons,add_sub_cancel] at h
  exact sub_pos.mp h

theorem strictMono (hr : 1 < r) : StrictMonoOn (fun g => F g r) (Ioi 1) :=
  diffs_strictMono (hs := []) (by simp) hr

theorem continuous (hr : 1 < r) : ContinuousOn (fun g => F g r) (Ioi 1) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have h : ContinuousAt (fun t : ℝ => t) x := continuousAt_id
  have h₁ : ContinuousAt (fun _ : ℝ => (1 : ℝ)) x := continuousAt_const
  have h₂ : ContinuousAt (fun _ : ℝ => r) x := continuousAt_const
  have hp := (Real.continuous_const_rpow (zero_lt_one.trans hr).ne').continuousAt (x := x)
  exact ((((h.add h₁).mul h₂).sub (h.sub h₁)).sub
    (((h.add h₁).sub ((h.sub h₁).mul h₂)).mul hp)).div (h.mul (h.sub h₁))
      (mul_ne_zero (zero_lt_one.trans hx).ne' (sub_pos.mpr hx).ne')

theorem diffs_continuous {hs : List ℝ} (hh : ∀ h ∈ hs, 0 < h) (hr : 1 < r) :
    ContinuousOn (fun g => diffs hs F g r) (Ioi 1) := by
  induction hs with
  | nil => exact continuous hr
  | cons h hs ih =>
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hh
    have hc : ContinuousOn (fun x : ℝ => x+h) (Ioi 1) :=
      (continuous_id.add continuous_const).continuousOn
    exact ((ih ht).comp hc (fun x hx => lt_trans hx (lt_add_of_pos_right x hp))).sub (ih ht)

/-- The quotient has a removable singularity at g = 1. -/
theorem limit (hr : 1 < r) :
    Tendsto (fun g => F g r) (𝓝[>] 1) (𝓝 (r^2-1-2*r*log r)) := by
  have h := zero_lt_one.trans hr
  let N := fun x : ℝ => (x+1)*r-(x-1)-((x+1)-(x-1)*r)*r^x
  have hp : HasDerivAt (fun x : ℝ => r^x) (r*log r) 1 := by
    simpa only [Real.rpow_def_of_pos h,mul_one,Real.exp_log h] using
      ((hasDerivAt_id' (1 : ℝ)).const_mul (log r)).exp
  have hn : HasDerivAt N (r^2-1-2*r*log r) 1 := by
    have hi := hasDerivAt_id' (1:ℝ)
    convert ((((hi.add_const 1).mul_const r).sub (hi.sub_const 1)).sub
      (((hi.add_const 1).sub ((hi.sub_const 1).mul_const r)).mul hp)) using 1
    rw [Real.rpow_one]
    ring
  have hn₁ : N 1 = 0 := by simp [N]
  rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field,hn₁] at hn
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hd := (hn.mono_left (nhdsGT_le_nhdsNE _)).div hi one_ne_zero
  rw [div_one] at hd
  refine hd.congr (fun x => ?_)
  rw [Pi.div_apply,sub_zero,div_div,mul_comm (x-1)]
  rfl

theorem lower (hg : 1 < g) (hr : 1 < r) : r^2-1-2*r*log r < F g r := by
  obtain ⟨x,hx,hxg⟩ := exists_between hg
  refine lt_of_le_of_lt (le_of_tendsto (limit hr) ?_) (strictMono hr hx hg hxg)
  filter_upwards [Ioo_mem_nhdsGT hx] with y hy using (strictMono hr hy.1 hx hy.2).le

theorem lower_pos (hr : 1 < r) : 0 < r^2-1-2*r*log r := by
  have h := zero_lt_one.trans hr
  have he := Caloric.exp_skew (log_pos hr)
  rw [Real.exp_neg,Real.exp_log h] at he
  linear_combination mul_lt_mul_of_pos_left he h - mul_inv_cancel₀ h.ne'

/-- Sharpness on every nonempty interval with an open left endpoint. -/
theorem lower_glb {G : ℝ} (hr : 1 < r) (hG : 1 < G) :
    IsGLB ((fun g => F g r) '' Ioo 1 G) (r^2-1-2*r*log r) := by
  constructor
  · rintro _ ⟨g,hg,rfl⟩
    exact (lower hg.1 hr).le
  · intro y hy
    refine ge_of_tendsto (limit hr) ?_
    filter_upwards [Ioo_mem_nhdsGT hG] with x hx using hy (mem_image_of_mem _ hx)

theorem infimum (hr : 1 < r) :
    IsGLB ((fun g => F g r) '' Ioi 1) (r^2-1-2*r*log r) := by
  constructor
  · rintro _ ⟨g,hg,rfl⟩
    exact (lower hg hr).le
  · intro y hy
    refine ge_of_tendsto (limit hr) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using hy (mem_image_of_mem _ hx)

/-- The coefficient of r^g vanishes at this formal endpoint. -/
theorem upper (hr : 1 < r) : F ((r+1)/(r-1)) r = (r-1)^2 := by
  have h := sub_pos.mpr hr
  have k : 0 < r+1 := by linarith
  have he : ((r+1)/(r-1)+1)-((r+1)/(r-1)-1)*r = 0 := by field_simp; ring
  rw [F,he,zero_mul,sub_zero,show (r+1)/(r-1)-1 = 2/(r-1) by field_simp; ring]
  field_simp
  ring

theorem image_Ioc {G : ℝ} (hr : 1 < r) (hG : 1 < G) :
    (fun g => F g r) '' Ioc 1 G = Ioc (r^2-1-2*r*log r) (F G r) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨lower hx.1 hr,(strictMono hr).monotoneOn hx.1 hG hx.2⟩
  · intro y hy
    have h : ∀ᶠ x in 𝓝[>] (1:ℝ), x ∈ Ioo 1 G := Ioo_mem_nhdsGT hG
    obtain ⟨x,hx,hyx⟩ := (h.and ((limit hr).eventually_lt_const hy.1)).exists
    have hc := (continuous hr).mono (show Icc x G ⊆ Ioi 1 from fun _ ht => hx.1.trans_le ht.1)
    obtain ⟨g,hg,hgy⟩ := intermediate_value_Ioc hx.2.le hc (show y ∈ Ioc (F x r) (F G r)
      from ⟨hyx,hy.2⟩)
    exact ⟨g,⟨hx.1.trans hg.1,hg.2⟩,hgy⟩

theorem image_Ioo (hr : 1 < r) :
    (fun g => F g r) '' Ioo 1 ((r+1)/(r-1)) = Ioo (r^2-1-2*r*log r) ((r-1)^2) := by
  have hG : 1 < (r+1)/(r-1) := (one_lt_div (sub_pos.mpr hr)).mpr (by linarith)
  rw [←upper hr]
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨lower hx.1 hr,strictMono hr hx.1 hG hx.2⟩
  · intro y hy
    obtain ⟨g,hg,rfl⟩ := (image_Ioc hr hG).symm ▸ (show y ∈ Ioc (r^2-1-2*r*log r)
      (F ((r+1)/(r-1)) r) from ⟨hy.1,hy.2.le⟩)
    refine ⟨g,⟨hg.1,lt_of_le_of_ne hg.2 ?_⟩,rfl⟩
    intro he
    exact hy.2.ne (congrArg (fun x => F x r) he)

end Kasumi.Impact.Shape
#print axioms Kasumi.Impact.Shape.flux
#print axioms Kasumi.Impact.Shape.one
#print axioms Kasumi.Impact.Shape.slope_one
#print axioms Kasumi.Impact.Shape.power_deriv
#print axioms Kasumi.Impact.Shape.first
#print axioms Kasumi.Impact.Shape.deriv_one
#print axioms Kasumi.Impact.Shape.second
#print axioms Kasumi.Impact.Shape.curvature
#print axioms Kasumi.Impact.Shape.diffs_cons
#print axioms Kasumi.Impact.Shape.diffs_zero
#print axioms Kasumi.Impact.Shape.diffs_deriv
#print axioms Kasumi.Impact.Shape.kernel
#print axioms Kasumi.Impact.Shape.kernel_convex
#print axioms Kasumi.Impact.Shape.rise
#print axioms Kasumi.Impact.Shape.diffs_pos
#print axioms Kasumi.Impact.Shape.convex_lift
#print axioms Kasumi.Impact.Shape.diffs_convex
#print axioms Kasumi.Impact.Shape.strictConvex
#print axioms Kasumi.Impact.Shape.diffs_strictMono
#print axioms Kasumi.Impact.Shape.strictMono
#print axioms Kasumi.Impact.Shape.continuous
#print axioms Kasumi.Impact.Shape.diffs_continuous
#print axioms Kasumi.Impact.Shape.limit
#print axioms Kasumi.Impact.Shape.lower
#print axioms Kasumi.Impact.Shape.lower_pos
#print axioms Kasumi.Impact.Shape.lower_glb
#print axioms Kasumi.Impact.Shape.infimum
#print axioms Kasumi.Impact.Shape.upper
#print axioms Kasumi.Impact.Shape.image_Ioc
#print axioms Kasumi.Impact.Shape.image_Ioo
