import ImpactEnvelopeHidden
import ImpactGermRisk

/-! Sharp isentropic split with positive pressure and temperature and positive curvature. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace


variable (e : Ends) {m : ℝ} {F : Plane → ℝ}

def heat (m : ℝ) (F : Plane → ℝ) := m*(F e.R - F (corner e))
def reversible (m : ℝ) (F : Plane → ℝ) := m*(F (corner e) - F e.L)
def limit (m : ℝ) := m * room e
def jump (m : ℝ) := m*(e.down e.R - e.up e.L)

theorem split (he : Matches e F) :
    reversible e m F + heat e m F = jump e m := by
  rw [reversible, heat, jump, he.1.eq_of_nhds, he.2.eq_of_nhds]
  ring

theorem limit_pos (hm : 0 < m) : 0 < limit e m := mul_pos hm (room_pos e)

theorem margin (hm : 0 < m) :
    limit e m ≤ jump e m - m*pval e.up e.L*(e.L 0-e.R 0) := by
  rw [limit, room, jump]
  apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hm.le).trans
  exact le_of_eq (by ring)

theorem heat_bound (hm : 0 < m) (hf : Stable F) (he : Matches e F) :
    heat e m F ∈ Ioo 0 (limit e m) := by
  obtain ⟨hl,hr⟩ := hidden_bounds e hf he
  rw [heat, he.2.eq_of_nhds, limit, room_eq]
  exact ⟨mul_pos hm (sub_pos.mpr hr), mul_lt_mul_of_pos_left (by linarith) hm⟩

theorem reversible_bound (hm : 0 < m) (hf : Stable F) (he : Matches e F) :
    0 < m*pval e.up e.L*(e.L 0-e.R 0) ∧
    m*pval e.up e.L*(e.L 0-e.R 0) < reversible e m F := by
  have hp : 0 < pval e.up e.L := neg_pos.mpr e.left.self_of_nhds.gradient.1
  exact ⟨mul_pos (mul_pos hm hp) (sub_pos.mpr e.compression),
    by linarith [(heat_bound e hm hf he).2,margin e hm, split e (m := m) he]⟩

theorem reach (hm : 0 < m) {q : ℝ} (hq : q ∈ Ioo 0 (limit e m)) :
    ∃ F, Good cone F ∧ Matches e F ∧ heat e m F = q := by
  have H := hq.2
  rw [limit,room_eq,mul_comm] at H
  have hu : e.down e.R - q/m ∈ Ioo (lower e) (e.down e.R) :=
    ⟨by linarith [(div_lt_iff₀ hm).mpr H],sub_lt_self _ (div_pos hq.1 hm)⟩
  obtain ⟨f,hf,he,hs⟩ := realize e hu
  exact ⟨f,hf,he,by rw [heat,he.2.eq_of_nhds,hs,sub_sub_cancel,mul_div_cancel₀ _ hm.ne']⟩

theorem exact_heat (hm : 0 < m) (q : ℝ) :
    (∃ F, Stable F ∧ Matches e F ∧ heat e m F = q) ↔ 0 < q ∧ q < limit e m := by
  constructor
  · rintro ⟨F,hF,he,rfl⟩
    exact heat_bound e hm hF he
  · intro h
    obtain ⟨F,hF,he,hq⟩ := reach e hm h
    exact ⟨F,fun y _ => hF y,he,hq⟩

theorem risk (hm : 0 < m) (y r : ℝ) :
    (∀ F, Stable F → Matches e F → |heat e m F - y| ≤ r) ↔
    |y-limit e m/2| + limit e m/2 ≤ r := by
  have h := Interface.Germ.open_minimax (limit_pos e hm) y r
  rw [zero_add, sub_zero] at h
  rw [← h]
  constructor
  · intro H q hq
    obtain ⟨F,hF,he,rfl⟩ := (exact_heat e hm q).mpr hq
    exact H F hF he
  · exact fun H _ hF he => H _ (heat_bound e hm hF he)

theorem unique_center (hm : 0 < m) (y : ℝ) :
    (∀ F, Stable F → Matches e F → |heat e m F-y| ≤ limit e m/2) ↔
    y = limit e m/2 := by
  rw [risk e hm, add_le_iff_nonpos_left,abs_nonpos_iff,sub_eq_zero]

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.split
#print axioms Kasumi.Impact.Envelope.limit_pos
#print axioms Kasumi.Impact.Envelope.margin
#print axioms Kasumi.Impact.Envelope.heat_bound
#print axioms Kasumi.Impact.Envelope.reversible_bound
#print axioms Kasumi.Impact.Envelope.reach
#print axioms Kasumi.Impact.Envelope.exact_heat
#print axioms Kasumi.Impact.Envelope.risk
#print axioms Kasumi.Impact.Envelope.unique_center
