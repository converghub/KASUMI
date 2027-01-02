import medium_vf_shock_base

/-! Normal currents in the shock frame and the two states selected by
the smooth profile. The effective pressure includes the viscous stress. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
open Filter
open scoped Topology

variable {M κ : ℝ}

theorem currents (hM : 1 < M) (hκ : 0 < κ) (t : ℝ) :
    let v := vol M κ t
    let ρ := 1/v
    let u := M*v
    let P := gasP M v - κ * slope M κ t / v
    ρ*u = M ∧ ρ*u^2 + P = M^2 + 1/2 ∧
      ρ*u*(internalE M v + u^2/2) + P*u = M*(1 + M^2/2) := by
  dsimp only
  rw [traction_eq hM hκ]
  have := vol_pos hM κ t
  unfold traction internalE
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem energy_rate (hM : 1 < M) (hκ : 0 < κ) (t : ℝ) :
    HasDerivAt (fun r => internalE M (vol M κ r))
      (-gasP M (vol M κ t) * slope M κ t + κ * slope M κ t ^ 2 / vol M κ t) t := by
  refine ((internal_rate M _).comp t (vol_rate hM hκ t)).congr_deriv ?_
  rw [← traction_eq hM hκ]
  ring

theorem upstream_vol (hM : 1 < M) (hκ : 0 < κ) : Tendsto (vol M κ) atBot (𝓝 1) := by
  have ha : 0 < (M^2-1)/κ := div_pos (by nlinarith) hκ
  have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ha)
  have h' := (tendsto_const_nhds (x := down M)).add
    ((tendsto_const_nhds (x := 1-down M)).div
      ((tendsto_const_nhds (x := (1:ℝ))).add h) (by norm_num))
  rw [add_zero,div_one,add_comm (down M) (1-down M),sub_add_cancel] at h'
  exact h'

theorem downstream_vol (hM : 1 < M) (hκ : 0 < κ) :
    Tendsto (vol M κ) atTop (𝓝 (down M)) := by
  have ha : 0 < (M^2-1)/κ := div_pos (by nlinarith) hκ
  have h := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  have h' := (tendsto_const_nhds (x := down M)).add
    ((tendsto_const_nhds (x := 1-down M)).div_atTop (tendsto_atTop_add_const_left _ 1 h))
  rw [add_zero] at h'
  exact h'

/-- Density, normal velocity, thermodynamic pressure, and material volume rate. -/
def state (M κ v : ℝ) := (1/v, M*v, gasP M v, residual M v / κ)

theorem state_continuous (M κ : ℝ) {v : ℝ} (hv : 0 < v) :
    ContinuousAt (state M κ) v := by
  have hv' := hv.ne'
  unfold state gasP adiabatic internalE residual
  fun_prop (disch := positivity)

theorem upstream_state (hM : 1 < M) (hκ : 0 < κ) :
    Tendsto (fun t => state M κ (vol M κ t)) atBot (𝓝 (1, M, 1/2, 0)) := by
  have h := (state_continuous M κ one_pos).tendsto.comp (upstream_vol hM hκ)
  simpa [state,gasP,adiabatic,internalE,residual,Function.comp_def] using h

theorem down_data (hM : 1 < M) :
    1/down M = Driven.ratio M ∧ M*down M = Driven.slip M ∧ gasP M (down M) = Driven.tailP M := by
  have hm := one_pos.trans hM
  unfold down Driven.slip Driven.ratio gasP adiabatic internalE Driven.tailP
  refine ⟨?_,?_,?_⟩ <;> field_simp
  ring

theorem downstream_state (hM : 1 < M) (hκ : 0 < κ) :
    Tendsto (fun t => state M κ (vol M κ t)) atTop
      (𝓝 (Driven.ratio M, Driven.slip M, Driven.tailP M, 0)) := by
  obtain ⟨hr,hu,hp⟩ := down_data hM
  have hs : state M κ (down M) = (Driven.ratio M, Driven.slip M, Driven.tailP M, 0) := by
    simp [state,hr,hu,hp,residual]
  rw [← hs]
  exact (state_continuous M κ (down_pos hM)).tendsto.comp (downstream_vol hM hκ)

/-- The sharp jump measures excess internal energy at the downstream volume. -/
theorem jump_heat (hM : 1 < M) :
    M * (adiabatic M (down M) - adiabatic M 1) / down M =
      2*(M^2-1)^3 / (9*M*(M^2+2)) := by
  have := one_pos.trans hM
  unfold adiabatic internalE down
  field_simp
  ring

theorem recorded_heat (hM : 1 < M) :
    M * (adiabatic M (down M) - adiabatic M 1) / down M = Reaction.heat (incident M) := by
  have := one_pos.trans hM
  obtain ⟨hi,hm,_⟩ := prescribed hM
  rw [jump_heat hM,Reaction.heat,Reaction.push,max_eq_left hi.le,hm]
  unfold incident
  field_simp
  ring

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.currents
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.energy_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.upstream_vol
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.downstream_vol
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.state_continuous
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.upstream_state
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.down_data
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.downstream_state
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.jump_heat
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.recorded_heat
