import shear_balance
import shear_solution
import shear_moments
import shear_cross

/-! Exact changes in integrated heat from changing only the pressure.
All common, unreflected water terms cancel before integration. -/
noncomputable section
namespace Kasumi.Antiplane
open Set

def mirror : Field := fun t X => (2-t)*unitPulse (t+4*X)^2
def overlap : Field := fun t X => (2-t)*unitPulse (t-4*X)*unitPulse (t+4*X)

theorem work_scale (l r t c : ℝ) (F : Field) :
    volumeWork l r t (fun z X => c*F z X) = c*volumeWork l r t F := by
  simp only [volumeWork,intervalIntegral.integral_const_mul]

theorem water_change {F H : Field} (h : Box (-0.5) 0 1 F) (a b : ℝ)
    (he : ∀ t ∈ Icc (0:ℝ) 1, ∀ X : ℝ,
      H t X = F t X + (a*mirror t X + b*overlap t X)) :
    volumeWork (-0.5) 0 1 H - volumeWork (-0.5) 0 1 F = a*(32/495) + b*(2/75) := by
  have hp := pulse_smooth.continuous
  let M : Field := fun t X => a*mirror t X
  let C : Field := fun t X => b*overlap t X
  have hm : Box (-0.5) 0 1 M := by
    apply Continuous.continuousOn
    dsimp [Function.uncurry,M,mirror]
    fun_prop
  have hc : Box (-0.5) 0 1 C := by
    apply Continuous.continuousOn
    dsimp [Function.uncurry,C,overlap]
    fun_prop
  have hl : (-0.5:ℝ) ≤ 0 := by norm_num
  have hw : volumeWork (-0.5) 0 1 H = volumeWork (-0.5) 0 1 (F+(M+C)) :=
    work_eq hl zero_le_one (fun t ht X _ => he t ht X)
  rw [hw,plus_work hl zero_le_one h (show Box (-0.5) 0 1 (M+C) from hm.add hc),
    plus_work hl zero_le_one hm hc,show volumeWork (-0.5) 0 1 M = a*(32/495) from
      (work_scale _ _ _ a mirror).trans (congrArg (a*·) reflected_moment),
    show volumeWork (-0.5) 0 1 C = b*(2/75) from
      (work_scale _ _ _ b overlap).trans (congrArg (b*·) cross_moment)]
  ring

theorem no_overlap (t X : ℝ) : unitPulse (-t-4*X)*unitPulse (t+4*X) = 0 := by
  rcases le_total (t+4*X) 0 with h|h
  · rw [pulse_support _ (Or.inl h),mul_zero]
  · rw [pulse_support (-t-4*X) (Or.inl (by linarith)),zero_mul]

theorem work_damping {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    damping t * decay t ^ 2 = (2-t)/4 := by
  rw [sq,← mul_assoc,(decay_range ht).2.2,decay]
  ring

theorem mirror_identity {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (p q X sign : ℝ) :
    damping t * 4 * (decay t * (B q unitPulse t X + sign*A unitPulse t X))^2 =
    damping t * 4 * (decay t * (B p unitPulse t X + sign*A unitPulse t X))^2 +
      ((refl q^2-refl p^2)*mirror t X + 2*sign*(refl q-refl p)*overlap t X) := by
  have hw (u : ℝ) : damping t * 4 * (decay t*u)^2 = (2-t)*u^2 := by
    rw [mul_pow]
    linear_combination 4*u^2 * work_damping ht
  rw [hw,hw]
  unfold mirror overlap B A
  linear_combination 2*(2-t)*(refl q-refl p) * no_overlap t X

theorem fluid_change {p : ℝ} (hp : p ∈ Ioo 1 1.3) (q : ℝ) :
    fluidHeat (wave q unitPulse) 1 - fluidHeat (wave p unitPulse) 1 =
    (refl q^2-refl p^2)*(32/495) + 2*(-1)*(refl q-refl p)*(2/75) := by
  apply water_change (relax_box (solve_wave hp pulse_smooth pulse_support).1.water.stress
    _ _ _ le_rfl)
  intro t ht X
  dsimp [wave,relaxField,relax,tf]
  convert mirror_identity ht p q X (-1) using 1 <;> ring

theorem water_drag_change {p : ℝ} (hp : p ∈ Ioo 1 1.3) (q : ℝ) :
    volumeWork (-0.5) 0 1 (dragField 4 (vf q unitPulse)) -
      volumeWork (-0.5) 0 1 (dragField 4 (vf p unitPulse)) =
    (refl q^2-refl p^2)*(32/495) + 2*1*(refl q-refl p)*(2/75) := by
  apply water_change (drag_box (solve_wave hp pulse_smooth pulse_support).1.water.vel
    _ _ _ le_rfl)
  intro t ht X
  dsimp [wave,dragField,drag,vf]
  convert mirror_identity ht p q X 1 using 1 <;> ring

theorem solid_terms (p : ℝ) :
    volumeWork 0 1 1 (dragField 2 (vs p unitPulse)) = 2*trans p^2*(32/495) ∧
    solidHeat (wave p unitPulse) 1 = 2*trans p^2*(32/495) := by
  let K : Field := fun t X => (2-t)/4*unitPulse (t-X)^2
  have hm : volumeWork 0 1 1 (fun t X => 2*trans p^2*K t X) = 2*trans p^2*(32/495) :=
    (work_scale _ _ _ _ K).trans (congrArg (2*trans p^2*·) solid_moment)
  rw [← hm]
  constructor <;> apply work_eq zero_le_one zero_le_one <;> intro t ht X _ <;>
    dsimp [wave,dragField,drag,relaxField,relax,ts,vs,K] <;>
    linear_combination 2*trans p^2*unitPulse (t-X)^2 * work_damping ht

theorem slip_term {p : ℝ} (hp : p ∈ Ioo 1 1.3) :
    friction p (wave p unitPulse) 1 = 2*trans p*(2-3*trans p)*(160/693) := by
  rw [← slip_moment,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  dsimp [wave,slip]
  obtain ⟨hu,_,hv,_⟩ := boundary_trace (p := p) pulse_support ht.1
  rw [hu,hv,refl]
  linear_combination -(2-3*trans p)*(decay t*unitPulse t)^2 * (trans_range hp).2.2

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.work_scale
#print axioms Kasumi.Antiplane.water_change
#print axioms Kasumi.Antiplane.no_overlap
#print axioms Kasumi.Antiplane.work_damping
#print axioms Kasumi.Antiplane.mirror_identity
#print axioms Kasumi.Antiplane.fluid_change
#print axioms Kasumi.Antiplane.water_drag_change
#print axioms Kasumi.Antiplane.solid_terms
#print axioms Kasumi.Antiplane.slip_term
