import medium_wave

/-! Dilation of moving gamma-two shocks. The normal and the number
of velocity components are unrestricted. The powers of time in
mass, entropy and heat flux follow from the states, including the
entropy lift used to define reversible compression. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Reaction
open NormalTrace (j u localState)
open Finset

variable {A : Type*} [Fintype A] {t : ℝ} (ht : 0 < t) (n : A → ℝ)
    (D : ℝ) (a b : NormalTrace.State A)

def dilate {t : ℝ} (ht : 0 < t) (a : NormalTrace.State A) : NormalTrace.State A where
  ρ := t^2*a.ρ
  p := t^4*a.p
  v := fun i => t*a.v i
  density := mul_pos (pow_pos ht _) a.density
  pressure := mul_pos (pow_pos ht _) a.pressure

theorem dilate_speed : u n (dilate ht a) = t*u n a := by
  rw [u,u,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem dilate_mass : j n (D*t) (dilate ht a) = t^3*j n D a := by
  rw [j,j,dilate_speed]
  dsimp only [dilate]
  ring

theorem dilate_energy : FrontHeat.E pistonGas (dilate ht a) = t^4*FrontHeat.E pistonGas a := by
  have hv : (∑ i, (dilate ht a).v i ^ 2) = t^2*(∑ i, a.v i ^ 2) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_pow _ _ _
  rw [FrontHeat.E,hv,FrontHeat.E]
  norm_num [FrontHeat.U,pistonGas,dilate]
  ring

theorem dilate_face (ha : FrontHeat.Admissible pistonGas n D a b) :
    FrontHeat.Admissible pistonGas n (D*t) (dilate ht a) (dilate ht b) := by
  have hp (c : NormalTrace.State A) : FrontHeat.p pistonGas (dilate ht c) = t^4*FrontHeat.p pistonGas c := by
    simp [FrontHeat.p,pistonGas,dilate]
  refine ⟨⟨?_,fun i => ?_,?_⟩,ha.2.1,?_⟩
  · rw [dilate_mass,dilate_mass,ha.1.mass]
  · rw [dilate_mass,dilate_mass,hp,hp]
    change t^3 * _ * (t*a.v i) + _ = t^3 * _ * (t*b.v i) + _
    linear_combination t^4 * ha.1.momentum i
  · rw [dilate_speed,dilate_speed,dilate_energy,dilate_energy,hp,hp]
    linear_combination t^5 * ha.1.energyFlux
  rw [dilate_mass]
  rcases ha.2.2 with ⟨hs,hj⟩|⟨hs,hj|hj⟩
  · exact .inl ⟨mul_lt_mul_of_pos_left hs (pow_pos ht _),mul_pos (pow_pos ht _) hj⟩
  · exact .inr ⟨congrArg (t^4 * ·) hs,.inl (congrArg (t^2 * ·) hj)⟩
  exact .inr ⟨congrArg (t^4 * ·) hs,.inr (by rw [hj,mul_zero])⟩

theorem dilate_entropy :
    StiffPhase.s pistonGas (localState n (dilate ht a)) =
      StiffPhase.s pistonGas (localState n a) := by
  simp only [StiffPhase.s,localState,pistonGas,dilate,Jump.Gas.s,
    Real.log_mul (pow_pos ht 4).ne' a.pressure.ne',
    Real.log_mul (pow_pos ht 2).ne' a.density.ne',Real.log_pow]
  norm_num
  ring

theorem dilate_rev :
    FrontHeat.rev pistonGas n (D*t) (dilate ht a) (dilate ht b) =
      t^5*FrontHeat.rev pistonGas n D a b := by
  have hs := dilate_entropy ht n a
  simp only [StiffPhase.s,pistonGas,one_mul] at hs
  rw [FrontHeat.rev,dilate_mass,FrontHeat.rev]
  simp only [StiffPhase.reversible,StiffPhase.lift,HeatSplit.lift,hs,StiffPhase.e,
    HeatSplit.e,pistonGas]
  dsimp only [localState,dilate]
  rw [Real.log_mul (pow_pos ht 2).ne' b.density.ne',Real.log_pow]
  norm_num
  rw [show (2:ℝ)*(2*Real.log t+Real.log b.ρ) = 2*Real.log b.ρ + 4*Real.log t by ring,
    ← add_assoc,Real.exp_add,show 4*Real.log t = Real.log (t^4) by norm_num [Real.log_pow],
    Real.exp_log (pow_pos ht 4)]
  have ha := a.density
  have hb := b.density
  field_simp
  ring

theorem dilate_shock (ha : FrontHeat.Admissible pistonGas n D a b) :
    FrontHeat.shock pistonGas n (D*t) (dilate ht a) (dilate ht b) =
      t^5*FrontHeat.shock pistonGas n D a b := by
  have hf (c : NormalTrace.State A) :
      FrontHeat.flux pistonGas n (D*t) (dilate ht c) = t^5*FrontHeat.flux pistonGas n D c := by
    rw [FrontHeat.flux,dilate_speed,FrontHeat.flux]
    norm_num [FrontHeat.U,pistonGas,dilate]
    ring
  have he := (FrontHeat.split (dilate_face ht n D a b ha)).1
  rw [hf,hf,dilate_rev] at he
  linear_combination t^5 * (FrontHeat.split ha).1 - he

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.dilate_speed
#print axioms Kasumi.FreeBoundary.Medium.Driven.dilate_mass
#print axioms Kasumi.FreeBoundary.Medium.Driven.dilate_energy
#print axioms Kasumi.FreeBoundary.Medium.Driven.dilate_face
#print axioms Kasumi.FreeBoundary.Medium.Driven.dilate_entropy
#print axioms Kasumi.FreeBoundary.Medium.Driven.dilate_rev
#print axioms Kasumi.FreeBoundary.Medium.Driven.dilate_shock
