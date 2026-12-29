import ImpactFoldRates

/-! Local lower bound at the centre. When e is smaller than the
squared span one sees linear recovery. Above it the fold dominates. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Real Set

variable {o : Shot} {L : Load} {c : Fluid} {k e : ℝ}
    (hc : Fits o c) (hs : signal o L c = critical hc)

theorem small_scales {A B d : ℝ} (ha : 0 < A) (hb : 0 < B) (hd : 0 < d) :
    ∃ m, 0 < m ∧ m < d ∧ A*m^2 ≤ 1/2 ∧ B*m ≤ 1/2 := by
  have hr := div_pos (by norm_num : (0:ℝ)<1/2) ha
  have hl := div_pos (by norm_num : (0:ℝ)<1/2) hb
  obtain ⟨m,hm,h⟩ := exists_between (lt_min hd (lt_min (Real.sqrt_pos.mpr hr) hl))
  obtain ⟨hu,hv⟩ := lt_min_iff.mp h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hv
  refine ⟨m,hm,hu,?_,?_⟩
  · rw [mul_comm,←le_div_iff₀ ha]
    exact (pow_le_pow_left₀ hm.le h₁.le 2).trans_eq (Real.sq_sqrt hr.le)
  rw [mul_comm]
  exact (le_div_iff₀ hb).mp h₂.le

theorem cross_error {A B m u : ℝ} (h₁ : A*m^2 ≤ 1/2) (h₂ : B*m ≤ 1/2)
    (hk : 1 < k) (he : 0 < e) (hu : u ∈ Icc (1:ℝ) k) :
    A*(m*localRate k e)^2 + B*(u-1)*(m*localRate k e) ≤ e := by
  have p := sub_pos.mpr hk
  have r : 0 < localRate k e := lt_min (Real.sqrt_pos.mpr he) (div_pos he p)
  have hq : (localRate k e)^2 ≤ e :=
    (pow_le_pow_left₀ r.le (min_le_left _ _) 2).trans_eq (Real.sq_sqrt he.le)
  have hl : (u-1)*localRate k e ≤ e := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 1) r.le).trans
      ((le_div_iff₀ p).mp (min_le_right _ _))
  have hi := mul_le_mul h₁ hq (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)
  have hj := mul_le_mul h₂ hl (mul_nonneg (sub_nonneg.mpr hu.1) r.le) (by norm_num : (0:ℝ) ≤ 1/2)
  linarith only [hi,hj]

include hc hs

theorem central_adversary :
    ∃ m > 0, ∀ k ∈ Ioc (1:ℝ) (3/2), ∀ e ∈ Ioc (0:ℝ) 1, ∃ a,
      nearby o L c a k e ∧ heatSlope o * m * localRate k e < c.heat o.d-a.heat o.d := by
  obtain ⟨C,d,hC,hd,H⟩ := fold_order hc hs
  have hp := mul_pos (mul_pos zero_lt_two o.Z_pos) (slope_pos o L)
  obtain ⟨m,hm,hz,h₁,h₂⟩ := small_scales (mul_pos hp hC) (noise_pos o L)
    (lt_min hd (sub_pos.mpr c.g.exponent))
  refine ⟨m,hm,fun k hk e he => ?_⟩
  let t := m*localRate k e
  have ht : 0 < t := mul_pos hm (local_rate_pos hk he.1)
  have hv : t < min d (c.g.γ-1) := by
    have hs : Real.sqrt e ≤ 1 := by simpa using Real.sqrt_le_sqrt he.2
    exact (mul_le_of_le_one_right hm.le ((min_le_left (Real.sqrt e) _).trans hs)).trans_lt hz
  have hf := o.open_allowed (show c.g.γ-t ∈ Ioo 1 o.G from
    ⟨by linarith only [hv.trans_le (min_le_right _ _)],(sub_lt_self _ ht).trans_le hc.allowed.2.1⟩)
  let a := o.material _ hf
  have ha : Fits o a := Shot.fits hf
  have hg : a.g.γ < c.g.γ := sub_lt_self _ ht
  have hi : c.g.γ-a.g.γ = t := sub_sub_cancel _ _
  have hj : |a.g.γ-c.g.γ| = t := by rw [abs_sub_comm,hi,abs_of_pos ht]
  obtain ⟨hl,hr⟩ := H a ha (hj.trans_lt (hv.trans_le (min_le_left _ _)))
  have hn := fold_narrow hc hs
  have hk' : |signal o L c-signal o L a| ≤ C*t^2 := by
    rw [abs_sub_comm,abs_of_nonneg ((mul_nonneg (gain_pos (narrow_soft hn)).le (sq_nonneg _)).trans hl)]
    rw [←sq_abs,hj] at hr
    exact hr
  refine ⟨a,⟨ha,fun u hu => ?_⟩,?_⟩
  · rw [abs_sub_comm]
    have hb := sweep_change ha hc hn ⟨hu.1,hu.2.trans hk.2⟩ hg
    rw [hi] at hb
    refine hb.trans ((add_le_add (mul_le_mul_of_nonneg_left hk' hp.le) le_rfl).trans ?_)
    rw [←mul_assoc]
    exact cross_error h₁ h₂ hk.1 he.1 hu
  have h₃ := heat_gap_lower hc ha hg
  rw [hi] at h₃
  rw [mul_assoc]
  exact h₃

theorem local_order :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ k ∈ Ioc (1:ℝ) (3/2), ∀ e ∈ Ioc (0:ℝ) 1,
      centralSafe o L c k e (centralReport o L c k e) (u * localRate k e) ∧
      ∀ y r, centralSafe o L c k e y r → l * localRate k e < r := by
  obtain ⟨m,hm,H⟩ := central_adversary hc hs
  refine ⟨heatSlope o*m/2,centerPrice o L,half_pos (mul_pos (heatSlope_pos o) hm),
    center_price_pos hc hs,fun k hk e he => ⟨center_upper hc hs hk he.1,fun y r h => ?_⟩⟩
  obtain ⟨a,ha,ht⟩ := H k hk e he
  have ha' := (abs_le.mp (h a ha)).2
  have hc' := (abs_le.mp (h c ⟨hc,fun _ _ => by simpa using he.1.le⟩)).1
  linarith only [ht,ha',hc']

theorem global_and_local (hi : c.g.γ < o.G) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ (k : ℝ) (hk : k ∈ Ioc (1:ℝ) (3/2)), ∀ e ∈ Ioc (0:ℝ) 1,
      (∀ (D : Shot.Policy (Interval k)) r, Safe o L e r D → l * globalRate k e < r) ∧
      (∀ y r, centralSafe o L c k e y r → l * localRate k e < r) ∧
      Safe o L e (u*globalRate k e) (endpoints o L hk.1.le e) ∧
      centralSafe o L c k e (centralReport o L c k e) (u * localRate k e) := by
  obtain ⟨l,u,hl,hu,H⟩ := local_order hc hs
  refine ⟨min (globalLow o L c) l,max (globalHigh o L) u,
    lt_min (global_low_pos hi L) hl,hu.trans_le (le_max_right _ _),fun k hk e he => ?_⟩
  have hv := rate_pos hk he.1
  have hw := local_rate_pos hk he.1
  have h₁ := H k hk e he
  exact ⟨fun _ _ hd => (mul_le_mul_of_nonneg_right (min_le_left _ _) hv.le).trans_lt
      (adaptive_lower hc hs hi hk he.1 hd),
    fun y r hr => (mul_le_mul_of_nonneg_right (min_le_right _ _) hw.le).trans_lt (h₁.2 y r hr),
    fun a ha y hy => (adaptive_upper hk he.1 (fold_narrow hc hs) a ha y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hv.le),
    fun b hb => (h₁.1 b hb).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le)⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.small_scales
#print axioms Kasumi.Impact.Echo.cross_error
#print axioms Kasumi.Impact.Echo.central_adversary
#print axioms Kasumi.Impact.Echo.local_order
#print axioms Kasumi.Impact.Echo.global_and_local
