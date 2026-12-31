import ImpactQuarterFactors
import ImpactEchoCross

/-! The derivative with respect to γ is strictly negative at the
quarter-pressure station for every admissible first record. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Real Set

variable {h g : ℝ}

def quarter (h g : ℝ) := prefactor h g * (1-damping h g)
def quarterRate (h g : ℝ) :=
  prefactor h g * logPrefactorRate h g * (1-damping h g) +
    prefactor h g * (damping h g * decayRate h g)

theorem quarter_deriv (p : Regime h g) :
    HasDerivAt (quarter h) (quarterRate h g) g := by
  apply ((prefactor_deriv p).mul ((damping_deriv p).const_sub 1)).congr_deriv
  rw [neg_neg]
  rfl

theorem quarter_eq (p : Regime h g) :
    speed g h (h/2) = quarter h g := by
  obtain ⟨_,ha,hb,_⟩ := bounds p
  rw [speed_formula p.lower p.strength (by rw [←mul_div_assoc]; exact hb),←mul_div_assoc,
    show (1-g*h/2)/(1+g*h) = (contrast h g)⁻¹ from (inv_div _ _).symm,
    Real.rpow_def_of_pos (inv_pos.mpr (show 0 < contrast h g from div_pos ha hb)),Real.log_inv,neg_mul]
  rfl

theorem coefficient (p : Regime h g) :
    3*contrast h g*(g-1)*logPrefactorRate h g =
      -((3-2*exponent g)*contrast h g+2*exponent g) := by
  obtain ⟨hg,ha,hb,_⟩ := bounds p
  have h₁ := sub_pos.mpr p.lower
  have hb' : 0 < 2-g*h := by linarith
  unfold contrast exponent logPrefactorRate
  field_simp
  ring

theorem power_coefficient (p : Regime h g) :
    3*contrast h g*(g-1)*decayRate h g =
    3*exponent g*(1-2*exponent g)*(contrast h g*Real.log (contrast h g)) +
    2*(exponent g)^2*((contrast h g)^2+contrast h g-2) := by
  obtain ⟨hg,ha,hb,_⟩ := bounds p
  have hx : 3*contrast h g*(g-1)*(Real.log (contrast h g)/(2*g^2)) =
      3*exponent g*(1-2*exponent g)*(contrast h g*Real.log (contrast h g)) := by
    unfold exponent
    field_simp
    ring
  rw [decayRate,mul_add,hx,add_comm]
  congr 1
  have hb' : 0 < 2-g*h := by linarith
  unfold contrast exponent
  field_simp
  ring

theorem quarter_identity (p : Regime h g) :
    3*contrast h g*(g-1)*quarterRate h g =
      -(prefactor h g*damping h g*test (exponent g) (contrast h g)) := by
  unfold quarterRate
  have h₁ := coefficient p
  have h₂ := power_coefficient p
  have h₃ := damping_cancel p
  unfold test
  linear_combination prefactor h g*(1-damping h g)*h₁ +
    prefactor h g*damping h g*h₂ +
    prefactor h g*((3-2*exponent g)*contrast h g+2*exponent g)*h₃

theorem quarter_neg (p : Regime h g) : quarterRate h g < 0 := by
  obtain ⟨_,ha,_,hr,hs⟩ := bounds p
  have hg := sub_pos.mpr p.lower
  have hp : 0 < prefactor h g := by unfold prefactor; positivity
  have hm := zero_lt_one.trans hs.1
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 3*contrast h g*(g-1) by positivity)
  rw [quarter_identity p,mul_zero]
  exact neg_neg_of_pos (mul_pos (mul_pos hp (Real.exp_pos _)) (test_pos _ hr hs))

theorem quarter_order {a b : ℝ} (p : Range a b h) :
    speed b h (h/2) < speed a h (h/2) := by
  have hr (g : ℝ) (hg : g ∈ Icc a b) : Regime h g :=
    ⟨p.width,p.first.trans_le hg.1,(mul_le_mul_of_nonneg_right hg.2 p.width.le).trans_lt p.sound⟩
  have hd := inc p.order (fun g hg => (quarter_deriv (hr g hg)).neg)
    (fun g hg => neg_pos.mpr (quarter_neg (hr g (Ioo_subset_Icc_self hg))))
  rw [quarter_eq (hr b ⟨p.order.le,le_rfl⟩),quarter_eq (hr a ⟨le_rfl,p.order.le⟩)]
  exact neg_lt_neg_iff.mp hd

theorem quarter_cut {a b c : ℝ} (p : Range a b h) (hc : c ∈ Ioo (-h) h)
    (he : speed a h c = speed b h c) : h/2 < c := by
  have hu : gap a b h (h/2) < 0 := sub_neg.mpr (quarter_order p)
  have hx : gap a b h c = 0 := sub_eq_zero.mpr he.symm
  rcases lt_trichotomy c (h/2) with h₁|h₁|h₁
  · have hq := late_increasing p (Ioo_subset_Ioc_self hc) hx.ge ⟨h₁,(half_lt_self p.width).le⟩
    exact (not_le.mpr hu (hx.ge.trans hq.le)).elim
  · exact (hu.ne (h₁ ▸ hx)).elim
  exact h₁

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.quarter_deriv
#print axioms Kasumi.Impact.Echo.quarter_eq
#print axioms Kasumi.Impact.Echo.coefficient
#print axioms Kasumi.Impact.Echo.power_coefficient
#print axioms Kasumi.Impact.Echo.quarter_identity
#print axioms Kasumi.Impact.Echo.quarter_neg
#print axioms Kasumi.Impact.Echo.quarter_order
#print axioms Kasumi.Impact.Echo.quarter_cut
