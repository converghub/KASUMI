import ImpactShape

/-! Optimal inverse stability of normalized heat. Secants of the
physical branch approach their infimum only at the open left endpoint. -/
noncomputable section
namespace Kasumi.Impact.Shape
open Real Set Filter
open scoped Topology

variable {g h r G : ℝ}

/-- Right derivative at 1 of the continuous extension in the exponent. -/
def L (r : ℝ) : ℝ := r*(r+1)*log r - r*(log r)^2 - r^2 + 1

def Lr (r : ℝ) : ℝ := (2*r-1)*log r + 1 - r - (log r)^2

theorem L_deriv (hr : 0 < r) : HasDerivAt L (Lr r) r := by
  have h := hasDerivAt_id' r
  have hl := Real.hasDerivAt_log hr.ne'
  convert (((((h.mul (h.add_const 1)).mul hl).sub (h.mul (hl.pow 2))).sub
    (h.pow 2)).add_const 1) using 1
  unfold Lr
  norm_num
  field_simp
  ring

theorem Lr_deriv (hr : 0 < r) :
    HasDerivAt Lr ((r-1)*(1+2*log r)/r) r := by
  have h := hasDerivAt_id' r
  have hl := Real.hasDerivAt_log hr.ne'
  convert ((((((h.const_mul 2).sub_const 1).mul hl).add_const 1).sub h).sub
    (hl.pow 2)) using 1
  norm_num
  field_simp
  ring

/-- The optimal secant lower bound exceeds half the limiting heat. -/
theorem L_lower (hr : 1 < r) : (r^2-1-2*r*log r)/2 < L r := by
  let f := fun x : ℝ => L x - (x^2-1-2*x*log x)/2
  let d := fun x : ℝ => Lr x - (x-1-log x)
  have hf (x : ℝ) (hx : 0 < x) : HasDerivAt f (d x) x := by
    have h := hasDerivAt_id' x
    have hl := Real.hasDerivAt_log hx.ne'
    convert (L_deriv hx).sub ((((h.pow 2).sub_const 1).sub
      ((h.const_mul 2).mul hl)).div_const 2) using 1
    unfold d
    norm_num
    field_simp
    ring
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt d (2*(x-1)*log x/x) x := by
    convert (Lr_deriv hx).sub (((hasDerivAt_id' x).sub_const 1).sub
      (Real.hasDerivAt_log hx.ne')) using 1
    field_simp
    ring
  apply sub_pos.mp
  refine rise (f := f) (by simp [f,L]) hf ?_ hr
  intro t ht
  refine rise (f := d) (d := fun x => 2*(x-1)*log x/x) (by simp [d,Lr]) hd ?_ ht
  intro x hx
  exact div_pos (mul_pos (mul_pos zero_lt_two (sub_pos.mpr hx)) (log_pos hx))
    (zero_lt_one.trans hx)

theorem L_pos (hr : 1 < r) : 0 < L r :=
  (half_pos (lower_pos hr)).trans (L_lower hr)

/-- Exact second-order remainder of the exponential used in the quotient. -/
def remainder (r g : ℝ) : ℝ :=
  (exp (log r * (g-1)) - 1 - log r * (g-1)) / (g-1)^2

theorem remainder_limit (hr : 1 < r) :
    Tendsto (remainder r) (𝓝[>] 1) (𝓝 ((log r)^2/2)) := by
  have hi : Tendsto (fun g : ℝ => g) (𝓝[>] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun g : ℝ => log r * (g-1)) (𝓝[>] 1) (𝓝 0) := by
    simpa only [sub_self,mul_zero] using (hi.sub_const 1).const_mul (log r)
  have h := ((Real.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto hz).tendsto_div_nhds_zero
  have hh := (h.const_mul ((log r)^2)).add_const ((log r)^2/2)
  rw [mul_zero,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp := sub_pos.mpr (show 1 < x from hx)
  have hl := log_pos hr
  norm_num [Function.comp_def,Finset.sum_range_succ,Nat.factorial_succ,remainder]
  field_simp
  ring

theorem slope_limit (hr : 1 < r) :
    Tendsto (fun g => (F g r - (r^2-1-2*r*log r))/(g-1)) (𝓝[>] 1) (𝓝 (L r)) := by
  have hi : Tendsto (fun g : ℝ => g) (𝓝[>] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hb := ((hi.add_const 1).sub ((hi.sub_const 1).mul_const r)).mul_const r
  have hd := (((hb.mul (remainder_limit hr)).const_sub
    (r*(r-1)*log r - (r^2-1-2*r*log r))).div hi one_ne_zero)
  rw [show (r*(r-1)*log r - (r^2-1-2*r*log r) -
    (1+1-(1-1)*r)*r*((log r)^2/2))/1 = L r by unfold L; ring] at hd
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx₁ : 1 < x := hx
  have hx₀ := zero_lt_one.trans hx₁
  have hx₂ := sub_pos.mpr hx₁
  have he : r^x = r*(1+log r*(x-1) + remainder r x * (x-1)^2) := by
    rw [remainder,div_mul_cancel₀ _ (sq_pos_of_pos hx₂).ne',
      ←Real.rpow_def_of_pos (zero_lt_one.trans hr),Real.rpow_sub_one (zero_lt_one.trans hr).ne']
    have h := zero_lt_one.trans hr
    field_simp
    ring
  rw [F,he,Pi.div_apply]
  field_simp
  ring

/-- Keep the extension distinct from the totalized quotient F at 1. -/
def extended (r g : ℝ) := if g = 1 then r^2-1-2*r*log r else F g r

theorem endpoint_deriv (hr : 1 < r) :
    HasDerivWithinAt (extended r) (L r) (Ici 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,slope_fun_def_field,
    show Ici (1:ℝ) \ {1} = Ioi 1 by ext x; simp [lt_iff_le_and_ne,ne_comm]]
  refine (slope_limit hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [extended,if_neg (show 1 < x from hx).ne',if_true]

theorem chord_limit (hr : 1 < r) (hg : 1 < g) :
    Tendsto (fun x => (F g r-F x r)/(g-x)) (𝓝[>] 1)
      (𝓝 ((F g r-(r^2-1-2*r*log r))/(g-1))) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact ((limit hr).const_sub (F g r)).div (hi.const_sub g) (sub_pos.mpr hg).ne'

/-- Every interior secant strictly exceeds the limiting slope. -/
theorem slope_strict (hr : 1 < r) (hg : 1 < g) (hgh : g < h) :
    L r < (F h r-F g r)/(h-g) := by
  obtain ⟨x,hx,hxg⟩ := exists_between hg
  have cv := strictConvex hr
  refine lt_of_le_of_lt (le_of_tendsto (slope_limit hr) ?_)
    (cv.slope_strict_mono_adjacent hx (hg.trans hgh) hxg hgh)
  filter_upwards [Ioo_mem_nhdsGT hx] with y hy
  refine le_trans (le_of_tendsto (chord_limit hr hy.1) ?_)
    (cv.slope_strict_mono_adjacent hy.1 hg hy.2 hxg).le
  filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
  exact (cv.slope_strict_mono_adjacent hz.1 hx hz.2 hy.2).le

theorem separation (hr : 1 < r) (hg : 1 < g) (hgh : g < h) :
    L r * (h-g) < F h r-F g r :=
  (lt_div_iff₀ (sub_pos.mpr hgh)).mp (slope_strict hr hg hgh)

def secants (r : ℝ) (s : Set ℝ) : Set ℝ :=
  {m | ∃ x ∈ s, ∃ y ∈ s, x < y ∧ m = (F y r-F x r)/(y-x)}

/-- Sharp on every domain containing a right neighborhood of 1, even
when neither limiting exponent is allowed as a physical state. -/
theorem slope_glb {s : Set ℝ} (hr : 1 < r) (hG : 1 < G)
    (hs : Ioo 1 G ⊆ s) (hu : s ⊆ Ioi 1) : IsGLB (secants r s) (L r) := by
  constructor
  · rintro _ ⟨x,hx,y,_,hxy,rfl⟩
    exact (slope_strict hr (hu hx) hxy).le
  · intro m hm
    refine ge_of_tendsto (slope_limit hr) ?_
    filter_upwards [Ioo_mem_nhdsGT hG] with y hy
    refine ge_of_tendsto (chord_limit hr hy.1) ?_
    filter_upwards [Ioo_mem_nhdsGT hy.1] with x hx
    exact hm ⟨x,hs ⟨hx.1,hx.2.trans hy.2⟩,y,hs hy,hx.2,rfl⟩

theorem inverse_strict (hr : 1 < r) (hg : 1 < g) (hh : 1 < h) (hne : g ≠ h) :
    |h-g| < (L r)⁻¹ * |F h r-F g r| := by
  rw [←div_eq_inv_mul,lt_div_iff₀ (L_pos hr),mul_comm]
  rcases lt_or_gt_of_ne hne with hgh | hhg
  · rw [abs_of_pos (sub_pos.mpr hgh),abs_of_pos (sub_pos.mpr (strictMono hr hg hh hgh))]
    exact separation hr hg hgh
  · rw [abs_sub_comm,abs_sub_comm (F h r),abs_of_pos (sub_pos.mpr hhg),
      abs_of_pos (sub_pos.mpr (strictMono hr hh hg hhg))]
    exact separation hr hh hhg

/-- Exact least Lipschitz constant for the inverse map on an open,
half-open or unrestricted physical branch starting at g = 1. -/
theorem inverse_optimal {s : Set ℝ} (hr : 1 < r) (hG : 1 < G)
    (hs : Ioo 1 G ⊆ s) (hu : s ⊆ Ioi 1) :
    IsLeast {c : ℝ | ∀ x ∈ s, ∀ y ∈ s, |y-x| ≤ c * |F y r-F x r|} (L r)⁻¹ := by
  constructor
  · intro x hx y hy
    by_cases hxy : x = y
    · simp [hxy]
    exact (inverse_strict hr (hu hx) (hu hy) hxy).le
  · intro c hc
    have bound (x y : ℝ) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y) :
        y-x ≤ c * (F y r-F x r) := by
      have h := hc x hx y hy
      rwa [abs_of_pos (sub_pos.mpr hxy),
        abs_of_pos (sub_pos.mpr (strictMono hr (hu hx) (hu hy) hxy))] at h
    have hp : 0 < c := by
      obtain ⟨x,hx,hxG⟩ := exists_between hG
      obtain ⟨y,hxy,hyG⟩ := exists_between hxG
      have h := bound x y (hs ⟨hx,hxG⟩) (hs ⟨hx.trans hxy,hyG⟩) hxy
      exact pos_of_mul_pos_left ((sub_pos.mpr hxy).trans_le h)
        (sub_nonneg.mpr (strictMono hr hx (hx.trans hxy) hxy).le)
    apply (inv_le_comm₀ (L_pos hr) hp).mpr
    apply (slope_glb hr hG hs hu).2
    rintro _ ⟨x,hx,y,hy,hxy,rfl⟩
    rw [le_div_iff₀ (sub_pos.mpr hxy),inv_mul_le_iff₀ hp]
    exact bound x y hx hy hxy

end Kasumi.Impact.Shape
#print axioms Kasumi.Impact.Shape.L_deriv
#print axioms Kasumi.Impact.Shape.Lr_deriv
#print axioms Kasumi.Impact.Shape.L_lower
#print axioms Kasumi.Impact.Shape.L_pos
#print axioms Kasumi.Impact.Shape.remainder_limit
#print axioms Kasumi.Impact.Shape.slope_limit
#print axioms Kasumi.Impact.Shape.endpoint_deriv
#print axioms Kasumi.Impact.Shape.chord_limit
#print axioms Kasumi.Impact.Shape.slope_strict
#print axioms Kasumi.Impact.Shape.separation
#print axioms Kasumi.Impact.Shape.slope_glb
#print axioms Kasumi.Impact.Shape.inverse_strict
#print axioms Kasumi.Impact.Shape.inverse_optimal
