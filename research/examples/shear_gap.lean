import shear_difference
import shear_pressures
import release_decision

/-! Differences have definite signs even after the pressure uncertainty
from the entire interval of intermediate solid states is included. -/
noncomputable section
namespace Kasumi.Antiplane
open Set Kasumi.Release

abbrev response (p : ℝ) := wave p unitPulse

theorem heat_changes {p q : ℝ} (hp : p ∈ Ioo 1 1.3) (hq : q ∈ Ioo 1 1.3) :
    resistance (response p) 1 - resistance (response q) 1 =
      (trans q-trans p)*(4*(2/75)+(4-6*(trans q+trans p))*(32/495)) ∧
    fluidHeat (response q) 1 - fluidHeat (response p) 1 =
      (trans q-trans p)*4*((2/75)-(1-(trans q+trans p))*(32/495)) ∧
    solidHeat (response q) 1 - solidHeat (response p) 1 =
      2*(trans q-trans p)*(trans q+trans p)*(32/495) ∧
    friction p (response p) 1 - friction q (response q) 1 =
      (trans q-trans p)*(6*(trans q+trans p)-4)*(160/693) := by
  obtain ⟨ha,hb⟩ := solid_terms p
  obtain ⟨hc,hd⟩ := solid_terms q
  have hw := water_drag_change hp q
  have hf := fluid_change hp q
  unfold refl at hw hf
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [resistance,response,wave]
    rw [ha,hc]
    linear_combination -hw
  · linear_combination hf
  · rw [response,response,hb,hd]
    ring
  · rw [response,response,slip_term hp,slip_term hq]
    ring

theorem in_range (b : Branch) : contactP b ∈ Ioo 1 1.3 := (post (bracket b)).2

theorem heat_gap {p q : ℝ} (hp : p ∈ Ioo 1 1.3) (hq : q ∈ Ioo 1 1.3)
    (hw : trans q + trans p ∈ Ioo 0.854 0.858)
    (hd : 0.0000138 < trans q - trans p) :
    0.00000044 < resistance (response p) 1 - resistance (response q) 1 ∧
    0.00000094 < fluidHeat (response q) 1 - fluidHeat (response p) 1 ∧
    0.00000152 < solidHeat (response q) 1 - solidHeat (response p) 1 ∧
    0.00000357 < friction p (response p) 1 - friction q (response q) 1 := by
  obtain ⟨a,b,c,d⟩ := heat_changes hp hq
  have hl := mul_lt_mul_of_pos_left hw.1 (show 0 < trans q - trans p by linarith only [hd])
  have hu := mul_lt_mul_of_pos_left hw.2 (show 0 < trans q - trans p by linarith only [hd])
  rw [a,b,c,d]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hd,hl,hu]

theorem heating_positive (b : Branch) :
    let p := contactP b
    0 < thinHeat b ∧ 0 < resistance (response p) 1 ∧ 0 < fluidHeat (response p) 1 ∧
    0 < solidHeat (response p) 1 ∧ 0 < friction p (response p) 1 := by
  let p := contactP b
  have hlo : trans (1.192:ℝ) < trans p - 0.0000138 := by
    have h : 0 < 2+3*p := by linarith only [(pressure_window b).1]
    rw [lt_sub_iff_add_lt,trans,trans,lt_div_iff₀ h]
    norm_num [trans]
    linarith only [(pressure_window b).1]
  have hhi : 0.0000138 < trans 1.196 - trans p := by
    have h : 0 < 2+3*p := by linarith only [(pressure_window b).1]
    rw [lt_sub_comm,trans,div_lt_iff₀ h]
    norm_num [trans]
    linarith only [(pressure_window b).2]
  have ht : trans p ∈ Ioo 0.427 0.429 := transmission_window b
  have ha := heat_gap (p := 1.192) (q := p) (by norm_num) (in_range b)
    (by have hw : trans 1.192 ∈ Ioo 0.427 0.429 := by norm_num [trans]
        exact ⟨by linarith only [ht.1,hw.1],by linarith only [ht.2,hw.2]⟩)
    (by linarith only [hlo])
  have hb := heat_gap (p := p) (q := 1.196) (in_range b) (by norm_num)
    (by have hw : trans 1.196 ∈ Ioo 0.427 0.429 := by norm_num [trans]
        exact ⟨by linarith only [ht.1,hw.1],by linarith only [ht.2,hw.2]⟩) hhi
  have h₁ := passive (p := 1.192) (by norm_num) (response 1.192) (t := 1) (by norm_num)
  have h₂ := passive (p := 1.196) (by norm_num) (response 1.196) (t := 1) (by norm_num)
  refine ⟨thin_positive b,?_,?_,?_,?_⟩
  · linarith only [hb.1,h₂.1]
  · linarith only [ha.2.1,h₁.2.1]
  · linarith only [ha.2.2.1,h₁.2.2.1]
  · linarith only [hb.2.2.2,h₂.2.2.2]

theorem five_gaps {y : ℝ} (hy : y ∈ Icc 0.6 0.601) :
    let p := contactP direct
    let q := contactP (split y hy)
    0.006 < thinHeat direct - thinHeat (split y hy) ∧
    0.00000044 < resistance (response p) 1 - resistance (response q) 1 ∧
    0.00000094 < fluidHeat (response q) 1 - fluidHeat (response p) 1 ∧
    0.00000152 < solidHeat (response q) 1 - solidHeat (response p) 1 ∧
    0.00000357 < friction p (response p) 1 - friction q (response q) 1 := by
  have h := transmission_window direct
  have k := transmission_window (split y hy)
  exact ⟨thin_drop hy,heat_gap (in_range _) (in_range _)
    ⟨by linarith only [h.1,k.1],by linarith only [h.2,k.2]⟩ (transmission_gap hy)⟩

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.heat_changes
#print axioms Kasumi.Antiplane.in_range
#print axioms Kasumi.Antiplane.heat_gap
#print axioms Kasumi.Antiplane.heating_positive
#print axioms Kasumi.Antiplane.five_gaps
