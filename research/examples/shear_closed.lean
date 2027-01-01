import shear_diagonal
import shear_incoming
import shear_gap

/-! Closed form of all four integrated transverse powers used in the
continuous control calculation. Each expression depends only on p. -/
noncomputable section
namespace Kasumi.Antiplane
open Set

def diagonal (p : ℝ) := (3/4)*(128/315) + (refl p^2-1)*(32/495)
def mixed (p : ℝ) := 1748/51975 + refl p*(2/75)

theorem incident_box (k : ℝ) :
    Box (-0.5) 0 1 (fun t X => incident t X + k*incidentPair t X) := by
  have hp := pulse_smooth.continuous
  apply Continuous.continuousOn
  unfold Function.uncurry incident incidentPair
  fun_prop

theorem water_exact (p : ℝ) :
    volumeWork (-0.5) 0 1 (dragField 4 (vf p unitPulse)) = diagonal p + 2*mixed p ∧
    fluidHeat (response p) 1 = diagonal p - 2*mixed p := by
  have hc : volumeWork (-0.5) 0 1 incidentPair = 1748/51975 := incoming_cross
  have hu : refl 2 = 0 := by norm_num [refl,trans]
  have h (k : ℝ) (hk : k = 1 ∨ k = -1) :
      volumeWork (-0.5) 0 1 (fun t X =>
        damping t * 4 * (decay t * (B p unitPulse t X + k*A unitPulse t X))^2) =
      diagonal p + 2*k*mixed p := by
    have he := water_change
      (H := fun t X => damping t * 4 * (decay t * (B p unitPulse t X + k*A unitPulse t X))^2)
      (incident_box (2*k)) (refl p^2) (2*k*refl p) (by
        intro t ht X
        dsimp only
        rw [mirror_identity ht 2,hu]
        unfold B A incident incidentPair
        rw [hu]
        have he := congrArg (fun z => 4*(unitPulse (-t-4*X) + k*unitPulse (t-4*X))^2*z) (work_damping ht)
        rcases hk with rfl|rfl <;> linarith only [he])
    rw [unreflected_moment,hc] at he
    unfold diagonal mixed
    linarith only [he]
  constructor
  · convert h 1 (Or.inl rfl) using 1
    apply work_eq (by norm_num) zero_le_one
    intro t _ X _
    dsimp [dragField,drag,vf]
    ring
    ring
  · convert h (-1) (Or.inr rfl) using 1
    · apply work_eq (by norm_num) zero_le_one
      intro t _ X _
      dsimp [response,wave,relaxField,relax,tf]
      ring
    · ring

theorem initial_energy (p : ℝ) : totalStored (response p) 0 = 256/315 := by
  have hm : (∫ X in (-0.5:ℝ)..0, unitPulse (-4*X)^2) = (128/315)/4 := by
    rw [intervalIntegral.integral_comp_mul_left (fun r => unitPulse r^2)
      (by norm_num : (-4:ℝ) ≠ 0),intervalIntegral.integral_symm,mul_zero,
      square_tail (by norm_num),intervalIntegral.integral_same,smul_eq_mul]
    norm_num
  have h₁ : stored 4 (1/4) (-0.5) 0 (vf p unitPulse) (tf p unitPulse) 0 =
      ∫ X in (-0.5:ℝ)..0, 8*unitPulse (-4*X)^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (-0.5:ℝ) ≤ 0)]
    intro X hx
    simp [energy,vf,tf,decay,A,B,pulse_support (4*X) (Or.inl (by linarith only [hx.2]))]
    ring
  have h₂ : stored 2 2 0 1 (vs p unitPulse) (ts p unitPulse) 0 =
      ∫ _ in (0:ℝ)..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro X hx
    simp [energy,ts,vs,pulse_support (-X) (Or.inl (neg_nonpos.mpr hx.1))]
  dsimp only [totalStored,response,wave]
  rw [h₁,h₂,intervalIntegral.integral_const_mul,hm]
  norm_num

theorem closed_heat {p : ℝ} (hp : p ∈ Ioo 1 1.3) :
    resistance (response p) 1 = diagonal p + 2*mixed p + 2*trans p^2*(32/495) ∧
    fluidHeat (response p) 1 = diagonal p - 2*mixed p ∧
    solidHeat (response p) 1 = 2*trans p^2*(32/495) ∧
    friction p (response p) 1 = 2*trans p*(2-3*trans p)*(160/693) ∧
    totalStored (response p) 1 = (1+refl p^2+2*trans p^2)*(128/315)/4 := by
  have ha : resistance (response p) 1 = diagonal p + 2*mixed p + 2*trans p^2*(32/495) :=
    congrArg₂ (· + ·) (water_exact p).1 (solid_terms p).1
  have h := shear_balance (solve_wave hp pulse_smooth pulse_support).1 (t := 1) (by norm_num)
  refine ⟨ha,(water_exact p).2,(solid_terms p).2,slip_term hp,?_⟩
  change totalStored (response p) 1 + resistance (response p) 1 + fluidHeat (response p) 1 +
    solidHeat (response p) 1 + friction p (response p) 1 = totalStored (response p) 0 at h
  rw [ha,(water_exact p).2,initial_energy,response,(solid_terms p).2,slip_term hp] at h
  unfold diagonal refl at h
  unfold response refl
  linarith only [h]

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.incident_box
#print axioms Kasumi.Antiplane.water_exact
#print axioms Kasumi.Antiplane.initial_energy
#print axioms Kasumi.Antiplane.closed_heat
