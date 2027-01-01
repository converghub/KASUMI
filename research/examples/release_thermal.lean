import release_root

/-! The two patterns dissipate different amounts of mechanical energy
per unit reference area and unit time. This comparison is independent
of any subsequent allocation of the dissipation to thermal channels. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

def emitted (b : Branch) :=
  speed water 1 (contactP b)*loss water 1 (contactP b) +
  S b.val (root b)*loss solid (P b.val) (contactP b) +
  S x b.val*loss solid (P x) (P b.val)

theorem water_output (b : Branch) :
    speed water 1 (contactP b)*loss water 1 (contactP b) ∈ Ioc 0 0.00128 := by
  obtain ⟨hz,hp,hq⟩ := post (bracket b)
  have hs := (rankine_hugoniot water le_rfl hp).1
  have he := dissipates water (by norm_num [water]) le_rfl hp
  have hv := (water_lax hp hq).2.2
  have hj : 0.875 ≤ J water (contactP b) := by
    unfold contactP
    rw [water_J hz]
    exact Real.le_sqrt_of_sq_le ((show (0.875:ℝ)^2 ≤ 1/1.3 by norm_num).trans
      (one_div_le_one_div_of_le (zero_lt_one.trans hp) hq.le))
  have hj' := (stretch_spec water hp.le).1
  refine ⟨mul_pos hs he,(mul_le_of_le_one_left he.le hv.le).trans ?_⟩
  unfold contactP at hj
  rw [loss_formula water le_rfl hp.le,J_base,show water.mu = 0 from rfl]
  simp only [zero_div,zero_mul,sub_zero,one_pow,mul_one]
  have h₁ := sub_nonneg.mpr hj'.2
  have h₂ := hj'.1
  calc
    _ ≤ (1-0.875)^3 * (1/(2*(0.875:ℝ)^2)) := by gcongr
    _ ≤ _ := by norm_num

theorem release_formula {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    loss solid (P a) (P b) = (b-a)^3*(a+b-1/(2*a^2*b^2)) := by
  rw [loss_formula solid (load ha) (load hb),recovered ha,recovered hb,
    show solid.mu = 3 from rfl]
  ring

theorem direct_output {z : ℝ} (hz : z ∈ Icc 0.978 0.982) :
    0.028 ≤ S x z * loss solid (P x) (P z) := by
  rw [release_formula start_stretch (post hz).1]
  have hs := (direct_enclosure hz).1
  have hx : 0 < x := start_stretch.1
  have hz' := (post hz).1.1
  have hd : 0 < 0.978 - x := by norm_num [x]
  have hr : 0 < x+0.978-1/(2*x^2*0.978^2) := by norm_num [x]
  have h : 0.978 ≤ z := hz.1
  have h₀ : 0 < z-x := by linarith
  calc
    _ ≤ 2.007*((0.978-x)^3*(x+0.978-1/(2*x^2*0.978^2))) := by norm_num [x]
    _ ≤ _ := by gcongr

theorem trailing_output {y z : ℝ} (hy : y ∈ Icc 0.6 0.601) (hz : z ∈ Icc 0.978 0.982) :
    S y z * loss solid (P y) (P z) ≤ 0.0168 := by
  have hs := (split_enclosure hy hz).2
  obtain ⟨yl,yu⟩ := hy
  obtain ⟨zl,zu⟩ := hz
  have hy' : y ∈ Ioc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  rw [release_formula hy' (post ⟨zl,zu⟩).1]
  have h₁ := hy'.1
  have h₂ : 0 < z := by linarith
  have h₃ : 0 < z-y := by linarith
  have h₄ : 0 ≤ S y z := by linarith only [hs.1]
  have h₅ := hs.2
  have hr : 0 ≤ y+z-1/(2*y^2*z^2) := by
    apply le_trans (show (0:ℝ) ≤ 0.6+0.978-1/(2*0.6^2*0.978^2) by norm_num)
    gcongr
  have hk : (0:ℝ) < 0.982-0.6 := by norm_num
  calc
    _ ≤ (2.031:ℝ)*((0.982-0.6)^3*(0.601+0.982-1/(2*0.601^2*0.982^2))) := by gcongr
    _ ≤ _ := by norm_num

theorem leading_output {y : ℝ} (hy : y ∈ Icc 0.6 0.601) :
    S x y * loss solid (P x) (P y) ≤ 0.0019 := by
  have hs := (split_enclosure hy (z := 0.978) ⟨le_rfl,by norm_num⟩).1
  obtain ⟨yl,yu⟩ := hy
  have hy' : y ∈ Ioc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  rw [loss_formula solid (load start_stretch) (load hy'),recovered start_stretch,
    recovered hy',show solid.mu = 3 from rfl,div_self (by norm_num : (3:ℝ) ≠ 0),one_mul]
  have h₁ := hy'.1
  have h₂ := start_stretch.1
  have h₃ : 0 < x-y := by unfold x; linarith
  have h₄ : 0 ≤ S x y := by linarith only [hs.1]
  have h₅ := hs.2
  have hr : 0 ≤ 1/(2*x^2*y^2)-(x+y) := by
    apply le_trans (show 0 ≤ 1/(2*x^2*0.601^2)-(x+0.601) by norm_num [x])
    gcongr
  have hk : 0 < x-0.6 := by norm_num [x]
  calc
    _ ≤ 2.076*((x-0.6)^3*(1/(2*x^2*0.6^2)-(x+0.6))) := by gcongr
    _ ≤ _ := by norm_num [x]

theorem emission_drop {y : ℝ} (hy : y ∈ Icc 0.6 0.601) :
    0.008 < emitted direct - emitted (split y hy) := by
  have he : loss solid (P x) (P x) = 0 := by simp [loss]
  unfold emitted
  rw [show direct.val = x from rfl, show (split y hy).val = y from rfl,he,mul_zero]
  have hd := (water_output direct).1
  have hw := (water_output (split y hy)).2
  unfold contactP at hd hw ⊢
  linarith only [hd,hw,direct_output (bracket direct),leading_output hy,
    trailing_output hy (bracket (split y hy))]

theorem emission_gap {y : ℝ} (hy : y ∈ Icc 0.6 0.601) :
    0.008 < |emitted direct - emitted (split y hy)| :=
  (emission_drop hy).trans_le (le_abs_self _)

end Kasumi.Release
end
#print axioms Kasumi.Release.water_output
#print axioms Kasumi.Release.release_formula
#print axioms Kasumi.Release.direct_output
#print axioms Kasumi.Release.trailing_output
#print axioms Kasumi.Release.leading_output
#print axioms Kasumi.Release.emission_drop
#print axioms Kasumi.Release.emission_gap
