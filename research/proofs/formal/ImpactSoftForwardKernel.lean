import ImpactFold

/-! A bound for the derivative of the release speed with respect to the gas
exponent. The comparison function vanishes at the start of the fan and
has a simple pole at zero effective pressure. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set Real

variable {h g t : ℝ}

/-- Control the derivative of the logarithmic slope even as the exponent
approaches one. -/
theorem soft_sensitivity_bound (p : Regime h g) (ht : t ∈ Icc (-h) h) :
    |sensitivity g h t| ≤ h / (1-g*t) := by
  obtain ⟨hg,ha,_⟩ := bounds p
  have hb := at_pressure p ht.2
  have hh := p.strength
  have hhg := lt_mul_of_one_lt_left hh p.lower
  rw [abs_le]
  constructor
  · have hl : sensitivity g h (-h) = -(h / (2*(1+g*h))) := by
      rw [sensitivity,show 1-g*(-h) = 1+g*h by ring]
      ring
    refine le_trans ?_ ((sensitivity_order p).monotoneOn
      ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1)
    rw [hl]
    exact neg_le_neg (div_le_div_of_nonneg_left hh.le hb (by
      linarith only [ha,mul_le_mul_of_nonneg_left ht.1 hg.le]))
  have hl : 1 - (1-g*t)/(1+g*h) ≤ Real.log (1+g*h) - Real.log (1-g*t) := by
    have q := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at q
    linarith only [q]
  have hk : 1 + (h+t)/(1+g*h) ∈ Icc (0:ℝ) 2 := by
    have hn : 0 ≤ h+t := by linarith only [ht.1]
    have hu : (h+t)/(1+g*h) ≤ 1 := (div_le_one ha).mpr
      (add_le_add (hhg.trans p.upper).le (ht.2.trans hhg.le))
    exact ⟨add_nonneg zero_le_one (div_nonneg hn ha.le),by linarith only [hu]⟩
  unfold sensitivity
  refine (add_le_add_right (sub_le_sub_left
    (div_le_div_of_nonneg_right hl (by positivity : (0:ℝ) ≤ 2*g^2)) _) _).trans ?_
  calc
    _ = t * (1+(h+t)/(1+g*h)) / (2*(1-g*t)) := by field_simp; ring
    _ ≤ h * 2 / (2*(1-g*t)) :=
      div_le_div_of_nonneg_right (mul_le_mul ht.2 hk.2 hk.1 hh.le) (by positivity)
    _ = _ := by field_simp; ring

theorem soft_density_bound (p : Regime h g) (ht : t ∈ Icc (-h) h) :
    density g h t ≤ (1+g*h)/(1-g*t) := by
  have hs := weakInc ht.1 (f := speed g h) (f' := density g h)
    (fun _ hx => speed_deriv h p.lower (at_pressure p (hx.2.trans ht.2)))
    (fun _ _ => (Real.exp_pos _).le)
  rw [origin p.lower p.strength,speed] at hs
  have hq := sub_nonneg.mp (nonneg_of_mul_nonneg_right hs
    (div_pos zero_lt_two (sub_pos.mpr p.lower)))
  rw [le_div_iff₀' (at_pressure p ht.2)]
  have hu := (bounds p).2.1
  exact hq.trans (Real.sqrt_le_iff.mpr ⟨hu.le,by
    rw [sq]
    exact le_mul_of_one_le_right hu.le (le_add_of_nonneg_right
      (mul_pos (bounds p).1 p.strength).le)⟩)

theorem soft_tilt_rate (p : Regime h g) (ht : t ∈ Icc (-h) h) :
    |density g h t * sensitivity g h t| ≤ h * (1+g*h) / (1-g*t)^2 := by
  rw [abs_mul,abs_of_pos (show 0 < density g h t from Real.exp_pos _)]
  refine (mul_le_mul (soft_density_bound p ht) (soft_sensitivity_bound p ht)
    (abs_nonneg _) (div_pos (bounds p).2.1 (at_pressure p ht.2)).le).trans_eq ?_
  rw [div_mul_div_comm,mul_comm (1+g*h),sq]

theorem soft_tilt_bound (p : Regime h g) (ht : t ∈ Icc (-h) h) :
    |tilt g h t| ≤ h*(t+h)/(1-g*t) := by
  let F := fun x => h*(x+h)/(1-g*x)
  let D := fun x => h*(1+g*h)/(1-g*x)^2
  have hf (x : ℝ) (hx : x ∈ Icc (-h) t) : HasDerivAt F (D x) x := by
    have hd := hasDerivAt_id' x
    apply (((hd.add_const h).const_mul h).div ((hd.const_mul g).const_sub 1)
      (at_pressure p (hx.2.trans ht.2)).ne').congr_deriv
    unfold D
    ring
  have hu (x : ℝ) (hx : x ∈ Icc (-h) t) := tilt_deriv p (hx.2.trans ht.2)
  have hv (x : ℝ) (hx : x ∈ Ioo (-h) t) :=
    abs_le.mp (soft_tilt_rate p (t := x) ⟨hx.1.le,hx.2.le.trans ht.2⟩)
  have hm := weakInc ht.1 (f := fun x => F x - tilt g h x)
    (f' := fun x => D x - density g h x * sensitivity g h x)
    (fun x hx => (hf x hx).sub (hu x hx)) (fun x hx => sub_nonneg.mpr (hv x hx).2)
  have hp := weakInc ht.1 (f := fun x => tilt g h x + F x)
    (f' := fun x => density g h x * sensitivity g h x + D x)
    (fun x hx => (hu x hx).add (hf x hx)) (fun x hx => neg_le_iff_add_nonneg.mp (hv x hx).1)
  have hz : F (-h) = 0 := by simp [F]
  simp only [hz,tilt_origin p,sub_zero,add_zero] at hm hp
  exact abs_le.mpr ⟨neg_le_iff_add_nonneg.mpr hp,sub_nonneg.mp hm⟩

variable {a b δ u : ℝ}

theorem soft_density_delta (p : Range a b h) (ht : t ∈ Icc (-h) h)
    (hδ : 0 < δ) (ha : δ ≤ 1-a*t) (hb : δ ≤ 1-b*t) :
    |density b h t - density a h t| ≤ 2*h/δ^2 * (b-a) := by
  have hr (g : ℝ) (hg : g ∈ Icc a b) : Regime h g :=
    ⟨p.width,p.first.trans_le hg.1,(mul_le_mul_of_nonneg_right hg.2
      p.width.le).trans_lt p.sound⟩
  have hd (g : ℝ) (hg : g ∈ Icc a b) :
      HasDerivAt (fun j => density j h t) (density g h t * sensitivity g h t) g :=
    (sensitivity_formula (hr g hg) ht.2).exp
  obtain ⟨g,hg,he⟩ := exists_hasDerivAt_eq_slope (fun j => density j h t)
    (fun j => density j h t * sensitivity j h t) p.order
    (fun j hj => (hd j hj).continuousAt.continuousWithinAt)
    (fun j hj => hd j (Ioo_subset_Icc_self hj))
  have q := hr g (Ioo_subset_Icc_self hg)
  have hz : δ ≤ 1-g*t := by
    rcases le_total 0 t with ht|ht
    · exact hb.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hg.2.le ht) _)
    exact ha.trans (sub_le_sub_left (mul_le_mul_of_nonpos_right hg.1.le ht) _)
  have hw : h*(1+g*h) ≤ 2*h := by
    rw [mul_comm h]
    exact mul_le_mul_of_nonneg_right (by linarith only [q.upper]) p.width.le
  have hk := sub_pos.mpr p.order
  rw [←(eq_div_iff hk.ne').mp he,abs_mul,abs_of_pos hk]
  exact mul_le_mul_of_nonneg_right ((soft_tilt_rate q ht).trans (div_le_div₀
    (mul_nonneg zero_le_two p.width.le) hw (sq_pos_of_pos hδ)
    (pow_le_pow_left₀ hδ.le hz 2))) hk.le

theorem soft_density_interval (p : Range a b h) (ht : t ∈ Icc (-h) u) (hu : u < h) :
    |density b h t - density a h t| ≤ 2*h/(h-u)^2 * (b-a) := by
  have hk (g : ℝ) (hg : 1 < g) (hs : g*h < 1) : h-u ≤ 1-g*t := by
    have hq := le_mul_of_one_le_left (sub_nonneg.mpr (ht.2.trans hu.le)) hg.le
    linarith only [hs,hq,ht.2]
  exact soft_density_delta p ⟨ht.1,ht.2.trans hu.le⟩ (sub_pos.mpr hu)
    (hk a p.first ((mul_lt_mul_of_pos_right p.order p.width).trans p.sound))
    (hk b (p.first.trans p.order) p.sound)

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.soft_sensitivity_bound
#print axioms Kasumi.Impact.Echo.soft_density_bound
#print axioms Kasumi.Impact.Echo.soft_tilt_rate
#print axioms Kasumi.Impact.Echo.soft_tilt_bound
#print axioms Kasumi.Impact.Echo.soft_density_delta
#print axioms Kasumi.Impact.Echo.soft_density_interval
