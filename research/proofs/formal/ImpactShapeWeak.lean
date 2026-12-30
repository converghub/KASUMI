import ImpactShapeSlope

/-! Weak compression r ↓ 1. The sharp inverse constant grows cubically
in 1/(r-1). Positive forward differences have explicit leading terms
at every order, even for unequal exponent increments. -/
noncomputable section
namespace Kasumi.Impact.Shape
open Set Filter Real
open scoped Topology

variable {g h r : ℝ}

/-- One use of the Cauchy mean value theorem transfers a normalized
right limit from a derivative to its primitive vanishing at 1. -/
theorem power_transfer {f d : ℝ → ℝ} {c : ℝ} {n : ℕ} (h₀ : f 1 = 0)
    (hd : ∀ t, 0 < t → HasDerivAt f (d t) t)
    (hl : Tendsto (fun t => d t/(t-1)^n) (𝓝[>] 1) (𝓝 c)) :
    Tendsto (fun t => f t/(t-1)^(n+1)) (𝓝[>] 1) (𝓝 (c/(n+1 : ℝ))) := by
  have hp (x : ℝ) : HasDerivAt (fun t : ℝ => (t-1)^(n+1)) ((n+1 : ℝ)*(x-1)^n) x := by
    simpa only [Nat.cast_succ,Nat.succ_sub_one,mul_one] using
      ((hasDerivAt_id' x).sub_const 1).pow (n+1)
  rw [tendsto_def]
  intro s hs
  obtain ⟨u,hu,hsu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (tendsto_def.mp (hl.div_const (n+1 : ℝ)) s hs)
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨u,hu,?_⟩
  intro t ht
  obtain ⟨x,hx,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f d ht.1
    (fun z hz => (hd z (zero_lt_one.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (zero_lt_one.trans hz.1)) (fun z => (z-1)^(n+1))
    (fun z => (n+1 : ℝ)*(z-1)^n)
    (fun z _ => (hp z).continuousAt.continuousWithinAt) (fun z _ => hp z)
  rw [h₀,sub_self,zero_pow (Nat.succ_ne_zero n),sub_zero,sub_zero] at he
  have hx₀ := sub_pos.mpr hx.1
  have ht₀ := sub_pos.mpr ht.1
  have ht' : f t/(t-1)^(n+1) = d x/(x-1)^n/(n+1 : ℝ) := by
    rw [div_div,div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -he
  rw [mem_preimage,ht']
  exact hsu ⟨hx.1,hx.2.trans ht.2⟩

theorem power_limit (g : ℝ) : Tendsto (fun r : ℝ => r^g) (𝓝[>] 1) (𝓝 1) := by
  simpa only [Real.one_rpow] using
    ((power_deriv g zero_lt_one).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 1)))

theorem power_slope (g : ℝ) :
    Tendsto (fun r : ℝ => (r^g-1)/(r-1)) (𝓝[>] 1) (𝓝 g) := by
  have hd := power_deriv g zero_lt_one
  rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field,Real.one_rpow,Real.one_rpow,mul_one] at hd
  exact hd.mono_left (nhdsGT_le_nhdsNE _)

/-- Unperturbed normalized heat has a third-order zero. -/
theorem weak_F (hg : 1 < g) :
    Tendsto (fun r : ℝ => F g r/(r-1)^3) (𝓝[>] 1) (𝓝 ((g+1)/6)) := by
  have h : Tendsto (fun r : ℝ => Frr g r/(r-1)^1) (𝓝[>] 1) (𝓝 (g+1)) := by
    have hp := (power_limit (g-2)).const_mul (g+1)
    rw [mul_one] at hp
    refine hp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h := sub_pos.mpr (show 1 < x from hx)
    rw [Frr,pow_one]
    field_simp
    ring
  have hd := power_transfer (slope_one g) (fun _ hr => second hg hr) h
  have hf := power_transfer (one g) (fun _ hr => first g hr) hd
  norm_num [div_div] at hf
  exact hf

/-- Leading coefficient of the best uniform lower bound on all secants. -/
theorem weak_L : Tendsto (fun r : ℝ => L r/(r-1)^3) (𝓝[>] 1) (𝓝 (1/6)) := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (Real.continuousAt_log (x := (1:ℝ)) one_ne_zero).tendsto.comp hi
  have hn := ((hl.const_mul 2).const_add 1).div hi one_ne_zero
  rw [Real.log_one,mul_zero,add_zero,div_one] at hn
  have h : Tendsto (fun r : ℝ => ((r-1)*(1+2*log r)/r)/(r-1)^1)
      (𝓝[>] 1) (𝓝 1) := by
    refine hn.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h := sub_pos.mpr (show 1 < x from hx)
    have h₁ := zero_lt_one.trans (show 1 < x from hx)
    simp only [Pi.div_apply,Function.comp_apply,pow_one]
    field_simp
    ring
  have hd := power_transfer (f := Lr) (d := fun r => (r-1)*(1+2*log r)/r)
    (by simp [Lr]) (fun _ hr => Lr_deriv hr) h
  have hf := power_transfer (f := L) (by simp [L]) (fun _ hr => L_deriv hr) hd
  norm_num [div_div] at hf
  exact hf

theorem weak_inverse :
    Tendsto (fun r : ℝ => (r-1)^3 * (L r)⁻¹) (𝓝[>] 1) (𝓝 6) := by
  have h := weak_L.inv₀ (by norm_num)
  simp only [inv_div,div_one] at h
  simpa only [div_eq_mul_inv] using h

def powerProduct (hs : List ℝ) (r : ℝ) : ℝ :=
  (hs.map (fun h => r^h-1)).prod

theorem product_limit (hs : List ℝ) :
    Tendsto (fun r : ℝ => powerProduct hs r/(r-1)^hs.length) (𝓝[>] 1) (𝓝 hs.prod) := by
  induction hs with
  | nil => simp [powerProduct]
  | cons h hs ih =>
    rw [List.prod_cons]
    refine ((power_slope h).mul ih).congr fun x => ?_
    rw [powerProduct,powerProduct,List.map_cons,List.prod_cons,List.length_cons,
      pow_succ,div_mul_div_comm,mul_comm (x-1)]

/-- Translation identity for the affine factor of the radial kernel. -/
theorem kernel_shift (hs : List ℝ) (g h : ℝ) (hr : 0 < r) :
    diffs hs Frr (g+h) r = r^h * diffs hs Frr g r +
      h*r^h*(r-1)*r^(g-2)*powerProduct hs r := by
  induction hs generalizing g with
  | nil =>
    change Frr (g+h) r = r^h * Frr g r + _
    rw [Frr,Frr,show g+h-2 = g-2+h by ring,Real.rpow_add hr]
    simp only [powerProduct,List.map_nil,List.prod_nil]
    ring
  | cons a hs ih =>
    rw [diffs_cons,diffs_cons,show g+h+a = g+a+h by ring,ih,ih,
      show g+a-2 = g-2+a by ring,Real.rpow_add hr]
    simp only [powerProduct,List.map_cons,List.prod_cons]
    ring

theorem kernel_limit (hs : List ℝ) (g : ℝ) :
    Tendsto (fun r : ℝ => diffs hs Frr g r/(r-1)^hs.length)
      (𝓝[>] 1) (𝓝 ((hs.length : ℝ)*hs.prod)) := by
  induction hs with
  | nil =>
    have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    change Tendsto (fun r : ℝ => Frr g r/(r-1)^0) _ _
    simpa only [Frr,pow_zero,div_one,List.length_nil,Nat.cast_zero,zero_mul,sub_self,mul_zero] using
      (((hi.sub_const 1).const_mul (g+1)).mul (power_limit (g-2)))
  | cons h hs ih =>
    have he := (((power_limit h).const_mul h).mul (power_limit (g-2))).mul (product_limit hs)
    have hd := ((power_slope h).mul ih).add he
    rw [List.length_cons,List.prod_cons,Nat.cast_succ,show
      ((hs.length : ℝ)+1)*(h*hs.prod) = h*((hs.length : ℝ)*hs.prod)+h*1*1*hs.prod by ring]
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h₀ := zero_lt_one.trans (show 1 < x from hx)
    have h₁ := sub_pos.mpr (show 1 < x from hx)
    rw [diffs_cons,kernel_shift hs g h h₀,pow_succ]
    field_simp
    ring

/-- For n ≥ 1 positive increments, the leading term has order n+2
and coefficient n times the product of the steps divided by (n+1)(n+2). -/
theorem weak_diffs {hs : List ℝ} (hh : ∀ h ∈ hs, 0 < h) (hg : 1 < g) :
    Tendsto (fun r : ℝ => diffs hs F g r/(r-1)^(hs.length+2)) (𝓝[>] 1)
      (𝓝 ((hs.length : ℝ)*hs.prod/(((hs.length : ℝ)+1)*((hs.length : ℝ)+2)))) := by
  have hd := power_transfer (diffs_zero hs slope_one g) (d := diffs hs Frr g)
    (fun _ hr => diffs_deriv hh hg (fun _ ht => second ht hr)) (kernel_limit hs g)
  have hf := power_transfer (diffs_zero hs one g) (d := diffs hs Fr g)
    (fun _ hr => diffs_deriv hh hg (fun t _ => first t hr)) hd
  rw [Nat.cast_succ,show (hs.length : ℝ)+1+1 = hs.length+2 by ring,div_div] at hf
  exact hf

theorem weak_diffs_coefficient {hs : List ℝ} (hne : hs ≠ []) (hh : ∀ h ∈ hs, 0 < h) :
    0 < (hs.length : ℝ)*hs.prod/(((hs.length : ℝ)+1)*((hs.length : ℝ)+2)) := by
  have h₀ : 0 < (hs.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
  have hprod (l : List ℝ) (hp : ∀ t ∈ l, 0 < t) : 0 < l.prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp hp
      exact mul_pos ha (ih hl)
  exact div_pos (mul_pos h₀ (hprod hs hh)) (by positivity)

theorem weak_secant (hg : 1 < g) (hgh : g < h) :
    Tendsto (fun r : ℝ => (F h r-F g r)/(r-1)^3) (𝓝[>] 1) (𝓝 ((h-g)/6)) := by
  have hd := (weak_F (hg.trans hgh)).sub (weak_F hg)
  rw [show (h+1)/6 - (g+1)/6 = (h-g)/6 by ring] at hd
  exact hd.congr fun _ => (sub_div _ _ _).symm

/-- Any fixed distinct pair of admissible exponents asymptotically
saturates the optimal inverse estimate as the compression vanishes. -/
theorem weak_saturation (hg : 1 < g) (hgh : g < h) :
    Tendsto (fun r : ℝ => L r * (h-g)/(F h r-F g r)) (𝓝[>] 1) (𝓝 1) := by
  have hp := sub_pos.mpr hgh
  have ht := (weak_L.mul_const (h-g)).div (weak_secant hg hgh) (by positivity)
  rw [show (1/6)*(h-g) = (h-g)/6 by ring,div_self (by positivity)] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx₁ := sub_pos.mpr (show 1 < x from hx)
  rw [Pi.div_apply,div_mul_eq_mul_div,div_div_div_cancel_right₀ (by positivity)]

end Kasumi.Impact.Shape
#print axioms Kasumi.Impact.Shape.power_transfer
#print axioms Kasumi.Impact.Shape.power_limit
#print axioms Kasumi.Impact.Shape.power_slope
#print axioms Kasumi.Impact.Shape.weak_F
#print axioms Kasumi.Impact.Shape.weak_L
#print axioms Kasumi.Impact.Shape.weak_inverse
#print axioms Kasumi.Impact.Shape.product_limit
#print axioms Kasumi.Impact.Shape.kernel_shift
#print axioms Kasumi.Impact.Shape.kernel_limit
#print axioms Kasumi.Impact.Shape.weak_diffs
#print axioms Kasumi.Impact.Shape.weak_diffs_coefficient
#print axioms Kasumi.Impact.Shape.weak_secant
#print axioms Kasumi.Impact.Shape.weak_saturation
