import reaction_load
import FrontHeat

/-! A normalized gamma-two gas incident on a moving receiver. These
are local traces for a compression wave at a given point and time.
The tangential velocities are free parameters. -/
noncomputable section
namespace Kasumi.Reaction
open NormalTrace

def pistonGas : StiffPhase.EOS := ⟨2,0,0,1,by norm_num,le_rfl,one_pos⟩

def normal : Fin 3 → ℝ := ![1,0,0]

def upstream (U b d : ℝ) : State (Fin 3) :=
  ⟨1,1/2,![U,b,d],one_pos,by norm_num⟩

def downstream (U b d r : ℝ) (h : 0 ≤ r) : State (Fin 3) where
  ρ := 3*(mach r)^2 / ((mach r)^2 + 2)
  p := 1/2 + push r
  v := ![U-r,b,d]
  density := by
    have hm := one_pos.trans_le (mach_one h)
    positivity
  pressure := add_pos_of_pos_of_nonneg (by norm_num) (push_nonneg _)

variable (U b d : ℝ) {r : ℝ}

theorem inlet_speed : u normal (upstream U b d) = U := by
  simp [u,normal,upstream,Fin.sum_univ_three]

theorem receiver_speed (h : 0 ≤ r) : u normal (downstream U b d r h) = U-r := by
  simp [u,normal,downstream,Fin.sum_univ_three]

theorem inlet_flux (r : ℝ) : j normal (U-mach r) (upstream U b d) = mach r := by
  rw [j,inlet_speed]
  simp [upstream]

theorem receiver_flux (h : 0 ≤ r) :
    j normal (U-mach r) (downstream U b d r h) = mach r := by
  rw [j,receiver_speed]
  change 3*(mach r)^2 / ((mach r)^2 + 2) * _ = _
  have hm : 0 < (mach r)^2+2 := by positivity
  field_simp
  linarith only [congrArg (mach r * ·) (mach_eq r)]

theorem pressure_jump (h : 0 ≤ r) :
    FrontHeat.p pistonGas (downstream U b d r h) -
      FrontHeat.p pistonGas (upstream U b d) = push r := by
  simp [FrontHeat.p,pistonGas,downstream,upstream]

theorem piston_internal (h : 0 ≤ r) :
    FrontHeat.flux pistonGas normal (U-mach r) (downstream U b d r h) -
      FrontHeat.flux pistonGas normal (U-mach r) (upstream U b d) = r*(1+push r)/2 := by
  rw [FrontHeat.flux,FrontHeat.flux,inlet_speed,receiver_speed]
  norm_num [FrontHeat.U,pistonGas,downstream,upstream,push,max_eq_left h]
  linarith only [congrArg (r * ·) (mach_eq r)]

theorem energy_normal (a : State (Fin 3)) (D : ℝ) :
    (u normal a-D)*FrontHeat.E pistonGas a =
      FrontHeat.flux pistonGas normal D a + j normal D a*(∑ i, a.v i^2)/2 := by
  rw [FrontHeat.E,FrontHeat.flux,j]
  ring

theorem piston_rh (h : 0 ≤ r) :
    FrontHeat.RH pistonGas normal (U-mach r) (upstream U b d) (downstream U b d r h) := by
  refine ⟨(inlet_flux U b d r).trans (receiver_flux U b d h).symm,?_,?_⟩
  · intro i
    rw [inlet_flux,receiver_flux]
    fin_cases i <;>
      norm_num [FrontHeat.p,pistonGas,upstream,downstream,normal,push,max_eq_left h]
    ring
  · rw [energy_normal,energy_normal,inlet_flux,receiver_flux,inlet_speed,receiver_speed,
      eq_add_of_sub_eq (piston_internal U b d h)]
    simp only [FrontHeat.p,pistonGas,upstream,downstream,Fin.sum_univ_three,push,max_eq_left h]
    norm_num [show (![U,b,d] : Fin 3 → ℝ) 2 = d from rfl,
      show (![U-r,b,d] : Fin 3 → ℝ) 2 = d from rfl]
    ring

theorem piston_admissible (h : 0 ≤ r) :
    FrontHeat.Admissible pistonGas normal (U-mach r) (upstream U b d)
      (downstream U b d r h) := by
  refine ⟨piston_rh U b d h,by norm_num [normal,Fin.sum_univ_three,show (![1,0,0] : Fin 3 → ℝ) 2 = 0 from rfl],?_⟩
  rcases h.eq_or_lt with he|he
  · subst r
    right
    have hm : mach 0 = 1 := by
      have ha := mach_one (r := 0) le_rfl
      nlinarith only [mach_eq 0,ha]
    exact ⟨by simp [upstream,downstream,push],.inl (by norm_num [upstream,downstream,hm])⟩
  · have hm := one_pos.trans_le (mach_one h)
    left
    rw [inlet_flux]
    exact ⟨lt_add_of_pos_right _ (show 0 < push r from by
      rw [push,max_eq_left h]; exact mul_pos hm he),hm⟩

theorem piston_lift {ρ : ℝ} (hr : 0 < ρ) :
    StiffPhase.lift pistonGas (localState normal (upstream U b d)) 0 ρ = ρ/2 := by
  norm_num [StiffPhase.lift,HeatSplit.lift,pistonGas,localState,upstream,Jump.Gas.s]
  rw [two_mul,Real.exp_add,Real.exp_add,Real.exp_log hr,Real.exp_log (by norm_num)]
  field_simp
  ring

theorem piston_rev (h : 0 ≤ r) :
    FrontHeat.rev pistonGas normal (U-mach r) (upstream U b d) (downstream U b d r h) =
      mach r * ((downstream U b d r h).ρ - 1) / 2 := by
  rw [FrontHeat.rev,StiffPhase.reversible,inlet_flux,
      piston_lift U b d (localState normal (downstream U b d r h)).density]
  norm_num [StiffPhase.e,HeatSplit.e,pistonGas,localState,upstream]
  ring

theorem piston_heat (h : 0 ≤ r) :
    FrontHeat.shock pistonGas normal (U-mach r) (upstream U b d) (downstream U b d r h) =
      heat r := by
  have he := (FrontHeat.split (piston_admissible U b d h)).1
  rw [piston_internal,piston_rev] at he
  rw [← (sub_eq_iff_eq_add'.mpr he)]
  have hm : 0 < (mach r)^2+2 := by positivity
  simp only [downstream,heat,push,max_eq_left h]
  field_simp
  linarith only [congrArg (((mach r+r)*((mach r)^2+2)) * ·) (mach_eq r)]

theorem piston_entropy (hp : 0 < r) :
    0 < FrontHeat.entropyFlux pistonGas normal (U-mach r) (downstream U b d r hp.le) -
      FrontHeat.entropyFlux pistonGas normal (U-mach r) (upstream U b d) := by
  have hi := FrontHeat.strict_iff (piston_admissible U b d hp.le)
  exact hi.2.mpr (hi.1.mp (by rw [piston_heat]; exact heat_strict hp))

theorem piston_power (h : 0 ≤ r) :
    push r * (U-r) + FrontHeat.rev pistonGas normal (U-mach r) (upstream U b d)
      (downstream U b d r h) + heat r = push r * U + r*(1-push r)/2 := by
  have he := (FrontHeat.split (piston_admissible U b d h)).1
  rw [piston_internal,piston_heat] at he
  linarith only [he]

/-- If the prescribed receiver velocity is strictly below the incoming
normal velocity, the moving speed and all downstream traces are forced. -/
theorem piston_unique {a : State (Fin 3)} {D : ℝ} (hp : 0 < r)
    (ha : FrontHeat.Admissible pistonGas normal D (upstream U b d) a)
    (hn : u normal a = U-r) :
    D = U-mach r ∧ a = downstream U b d r hp.le := by
  have hi : j normal D (upstream U b d) = U-D := by
    rw [j,inlet_speed]
    simp [upstream]
  have hm : j normal D a = U-D := ha.1.mass.symm.trans hi
  have hz : U-D ≠ 0 := by
    intro h0
    rw [j,hn,h0] at hm
    have ht := (mul_eq_zero.mp hm).resolve_left a.density.ne'
    linarith only [ht,h0,hp]
  have hu : a.v 0 = U-r := by simpa [u,normal,Fin.sum_univ_three] using hn
  have hv : a.v = ![U-r,b,d] := by
    funext i
    have ht := ha.1.momentum i
    rw [hi,hm] at ht
    fin_cases i
    · exact hu
    · apply mul_left_cancel₀ hz
      simpa [normal,upstream] using ht.symm
    · apply mul_left_cancel₀ hz
      change (U-D) * a.v 2 = (U-D) * d
      change (U-D) * d + _ * (0:ℝ) = (U-D) * a.v 2 + _ * (0:ℝ) at ht
      simpa using ht.symm
  have hP : a.p = 1/2 + (U-D)*r := by
    have ht := ha.1.momentum 0
    rw [hi,hm,hu] at ht
    simp [normal,upstream,FrontHeat.p,pistonGas] at ht
    linarith only [ht]
  have hpos : 0 < U-D := by
    rcases ha.2.2 with h|h
    · exact h.2.trans_eq hi
    · have he : 1/2 = a.p := h.1
      exact (hz ((mul_eq_zero.mp (show (U-D)*r = 0 by linarith only [hP,he])).resolve_right
        hp.ne')).elim
  have hM : 2*(U-D)^2 = 3*r*(U-D) + 2 := by
    have he := ha.1.energyFlux
    rw [energy_normal,energy_normal,inlet_speed,hn,hi,hm,FrontHeat.flux,FrontHeat.flux,
      inlet_speed,hn] at he
    norm_num [FrontHeat.U,FrontHeat.p,pistonGas,upstream,Fin.sum_univ_three,hv,hP,
      show (![U,b,d] : Fin 3 → ℝ) 2 = d from rfl,
      show (![U-r,b,d] : Fin 3 → ℝ) 2 = d from rfl] at he
    apply mul_left_cancel₀ hp.ne'
    linarith only [he]
  have heq : U-D = mach r := by
    have ht : 0 < 2*(U-D)-3*r := by
      exact pos_of_mul_pos_right (by linarith only [hM] : 0 < (U-D)*(2*(U-D)-3*r)) hpos.le
    have hn' : 0 < 2*(U-D)-3*r+2*mach r := by linarith only [ht,mach_one hp.le]
    apply mul_right_cancel₀ hn'.ne'
    linarith only [hM,mach_eq r]
  have hD : D = U-mach r := by linarith only [heq]
  refine ⟨hD,?_⟩
  have he : a.p = (downstream U b d r hp.le).p := by
    rw [hP,heq]
    exact congrArg ((1/2 : ℝ) + ·) (by simp [push,max_eq_left hp.le])
  have hρ : a.ρ = (downstream U b d r hp.le).ρ := by
    have hf := receiver_flux U b d hp.le
    rw [j,receiver_speed] at hf
    rw [j,hn,heq,hD] at hm
    have hh : U-r-(U-mach r) ≠ 0 :=
      right_ne_zero_of_mul (hf.trans_ne (one_pos.trans_le (mach_one hp.le)).ne')
    exact mul_right_cancel₀ hh (hm.trans hf.symm)
  have ext (s t : State (Fin 3)) (hd : s.ρ = t.ρ) (he : s.p = t.p) (hv : s.v = t.v) :
      s = t := by
    cases s
    cases t
    simp only [State.mk.injEq]
    exact ⟨hd,he,hv⟩
  exact ext _ _ hρ he hv

end Kasumi.Reaction
end
#print axioms Kasumi.Reaction.inlet_speed
#print axioms Kasumi.Reaction.receiver_speed
#print axioms Kasumi.Reaction.inlet_flux
#print axioms Kasumi.Reaction.receiver_flux
#print axioms Kasumi.Reaction.pressure_jump
#print axioms Kasumi.Reaction.piston_internal
#print axioms Kasumi.Reaction.energy_normal
#print axioms Kasumi.Reaction.piston_rh
#print axioms Kasumi.Reaction.piston_admissible
#print axioms Kasumi.Reaction.piston_lift
#print axioms Kasumi.Reaction.piston_rev
#print axioms Kasumi.Reaction.piston_heat
#print axioms Kasumi.Reaction.piston_entropy
#print axioms Kasumi.Reaction.piston_power
#print axioms Kasumi.Reaction.piston_unique
