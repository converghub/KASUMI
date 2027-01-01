import shear_data
import release_guarantee

/-! The same contact pressure that solves the longitudinal scattering
problem controls the tangential transmission at the material interface. -/
noncomputable section
namespace Kasumi.Antiplane
open Set Kasumi.Release

theorem pressure_window (b : Branch) : contactP b ∈ Ioo 1.193 1.195 := by
  obtain ⟨hl,hr⟩ := endpoints_order b
  have hi : root b < 0.98027 :=
    ((root_strict.monotone hr).trans direct_decimal.2).trans_lt (by norm_num)
  have lo : 0.98025 < root b :=
    lt_of_lt_of_le (by norm_num) (first_decimal.1.trans (root_strict.monotone hl))
  have h : root b ∈ Ici 0.6 := by
    apply mem_Ici.mpr
    linarith only [lo]
  exact ⟨lt_trans (by norm_num [P]) (P_anti h (by norm_num) hi),
    lt_trans (P_anti (by norm_num) h lo) (by norm_num [P])⟩

theorem transmission_window (b : Branch) :
    trans (contactP b) ∈ Ioo 0.427 0.429 := by
  obtain ⟨hl,hr⟩ := pressure_window b
  have h : 0 < 2+3*contactP b := by linarith only [hl]
  exact ⟨(lt_div_iff₀ h).mpr (by linarith only [hl]),
    (div_lt_iff₀ h).mpr (by linarith only [hr])⟩

theorem transmission_gap {y : ℝ} (hy : y ∈ Icc 0.6 0.601) :
    0.0000138 < trans (contactP (split y hy)) - trans (contactP direct) := by
  let p := contactP direct
  let q := contactP (split y hy)
  have hp : p ∈ Ioo 1.193 1.195 := pressure_window direct
  have hq : q ∈ Ioo 1.193 1.195 := pressure_window _
  have hp' : 0 < 2+3*p := by linarith only [hp.1]
  have hq' : 0 < 2+3*q := by linarith only [hq.1]
  have hu : (2+3*p)*(2+3*q) ≤ (2+3*1.195:ℝ)*(2+3*1.195) :=
    mul_le_mul (by linarith only [hp.2]) (by linarith only [hq.2]) hq'.le (by norm_num)
  have hgap : 0.00010855 < q-p := (contact_gap hy).1
  change 0.0000138 < trans q - trans p
  rw [show trans q - trans p = 4*(q-p)/((2+3*p)*(2+3*q)) by
    unfold trans
    field_simp
    ring]
  exact (lt_div_iff₀ (mul_pos hp' hq')).mpr (by linarith only [hu,hgap])

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.pressure_window
#print axioms Kasumi.Antiplane.transmission_window
#print axioms Kasumi.Antiplane.transmission_gap
