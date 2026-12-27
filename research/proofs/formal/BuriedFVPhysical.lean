import BuriedFVTrainLedger

/-! Prior-only physical heating ranges and their exact secant partition. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

def shockHeat (p t : ℝ) := 4*rate p*t
def workHeat (p t : ℝ) := 4*(p-1-rate p)*t
def share (p q : ℝ) := 16/((p+3)*(q+3))

theorem lower_admits (a : Range) : Admits a a.lo := ⟨le_rfl,a.valid⟩
theorem upper_admits (a : Range) : Admits a a.hi := ⟨a.valid,le_rfl⟩

variable {q : ℝ} (u : Admits a p) (v : Admits a q)
include u v
theorem share_range : 0 < share p q ∧ share p q < 1 := by
  have hp := strong u
  have hq := strong v
  have hh : 16 < (p+3)*(q+3) := by
    linarith only [hp,hq,mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq)]
  have hv : 0 < (p+3)*(q+3) := by linarith
  exact ⟨div_pos (by norm_num) hv,(div_lt_one hv).mpr hh⟩

theorem split_secant (t : ℝ) :
    shockHeat q t - shockHeat p t = (1-share p q)*(actual q t - actual p t) ∧
    workHeat q t - workHeat p t = share p q*(actual q t - actual p t) := by
  have hp := positive u
  have hq := positive v
  unfold shockHeat workHeat actual share
  rw [rate_form u,rate_form v]
  constructor <;> field_simp <;> ring

theorem physical_order (hpq : p ≤ q) (ht : 0 ≤ t) :
    actual p t ≤ actual q t ∧ shockHeat p t ≤ shockHeat q t ∧ workHeat p t ≤ workHeat q t := by
  have ha : actual p t ≤ actual q t := by
    unfold actual
    exact mul_le_mul_of_nonneg_right (by linarith) ht
  obtain ⟨hs,hw⟩ := split_secant u v t
  obtain ⟨h1,h2⟩ := share_range u v
  refine ⟨ha,sub_nonneg.mp ?_,sub_nonneg.mp ?_⟩
  · rw [hs]
    exact mul_nonneg (sub_nonneg.mpr h2.le) (sub_nonneg.mpr ha)
  rw [hw]
  exact mul_nonneg h1.le (sub_nonneg.mpr ha)

omit v in
theorem prior_bounds (ht : 0 ≤ t) :
    actual p t ∈ Icc (actual a.lo t) (actual a.hi t) ∧
    shockHeat p t ∈ Icc (shockHeat a.lo t) (shockHeat a.hi t) ∧
    workHeat p t ∈ Icc (workHeat a.lo t) (workHeat a.hi t) := by
  obtain ⟨h1,h2,h3⟩ := physical_order (lower_admits a) u u.1 ht
  obtain ⟨k1,k2,k3⟩ := physical_order u (upper_admits a) u.2 ht
  exact ⟨⟨h1,k1⟩,⟨h2,k2⟩,⟨h3,k3⟩⟩

omit v in
theorem positive_parts (ht : 0 < t) : 0 < shockHeat p t ∧ 0 < workHeat p t := by
  have hr := rate_pos u
  have hp := strong u
  have hv : 0 < p-1-rate p := by
    rw [rate_form u]
    have hs : 16/(p+3) < 4 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith only [hs]
  exact ⟨mul_pos (mul_pos (by norm_num) hr) ht,mul_pos (mul_pos (by norm_num) hv) ht⟩

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.lower_admits
#print axioms Kasumi.BuriedFV.upper_admits
#print axioms Kasumi.BuriedFV.share_range
#print axioms Kasumi.BuriedFV.split_secant
#print axioms Kasumi.BuriedFV.physical_order
#print axioms Kasumi.BuriedFV.prior_bounds
#print axioms Kasumi.BuriedFV.positive_parts
