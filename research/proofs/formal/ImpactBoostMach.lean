import ImpactBoostInterface

/-! A laboratory Mach number is a frame-dependent observation. The
normal Mach number relative to a moving wave is not. Both observations
here use the velocity, density and pressure of the actual continuum body.
The sound speed uses the effective pressure of the stiffened gas. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine Finset

def laboratoryMach (g : StiffPhase.EOS) (b : Body) (x : X) :=
  Real.sqrt (b.ρ x * (∑ i, b.v x i ^ 2) / (g.γ * (b.p x + g.pInf)))

def normalMach (g : StiffPhase.EOS) (b : Body) (x : X) (n : Vec) (D : ℝ) :=
  Real.sqrt (b.ρ x * (dot n (b.v x) - D)^2 / (g.γ * (b.p x + g.pInf)))

variable {g : StiffPhase.EOS} {b l r : Body} {x : X} {n : Vec} {D : ℝ}
  {a : NormalTrace.State Axis}

theorem laboratory_gas (h : Interface.Gas g b x a n) :
    laboratoryMach g b x = FrontHeat.mach g a := by
  rw [laboratoryMach,h.density,h.velocity,h.pressure,FrontHeat.p,sub_add_cancel]
  rfl

theorem normal_mach (c : Vec) (g : StiffPhase.EOS) (b : Body) (x : X) (n : Vec) (D : ℝ) :
    normalMach g (body c b) x n (D + dot n c) = normalMach g b (pull c x) n D := by
  simp only [normalMach,body,Function.comp_apply,Contact.dot_add,add_sub_add_right_eq_sub]

theorem prescribed_vector (h : Interface.Gas g b x a n) {d : Vec} (hd : dot d d = 1)
    {M : ℝ} (hm : 0 ≤ M) :
    let v := (M * Real.sqrt (g.γ * a.p / a.ρ)) • d
    let c := v - b.v x
    (body c b).v (pull (-c) x) = v ∧
    laboratoryMach g (body c b) (pull (-c) x) = M := by
  intro v c
  have hv : (body c b).v (pull (-c) x) = v := by
    change b.v (pull c (pull (-c) x)) + (v - b.v x) = v
    rw [pull_neg,add_comm,sub_add_cancel]
  refine ⟨hv,?_⟩
  have hs : (∑ i, v i ^ 2) = (M * Real.sqrt (g.γ * a.p / a.ρ))^2 := by
    have he : (∑ i, d i ^ 2) = 1 := by simpa only [dot,pow_two] using hd
    simp only [v,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum,he,mul_one]
  have hg := zero_lt_one.trans g.exponent
  have hp := a.pressure
  have hr := a.density
  rw [laboratoryMach,hv,hs]
  simp only [body,Function.comp_apply,pull_neg,h.density,h.pressure,FrontHeat.p,sub_add_cancel]
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have he : a.ρ * (M ^ 2 * (g.γ * a.p / a.ρ)) / (g.γ * a.p) = M ^ 2 := by
    field_simp
  rw [he,Real.sqrt_sq hm]

/-- A single translation realizes the requested laboratory vector at
one gas trace. The moving interface, both relative Mach readings and
the two spatial velocity gradients are carried along together. -/
theorem laboratory_orbit {a' : NormalTrace.State Axis} (hl : Interface.Gas g l x a n)
    (hr : Interface.Gas g r x a' n) (ho : FrontHeat.Oriented g n D a a')
    {d : Vec} (hd : dot d d = 1) {M : ℝ} (hm : 0 ≤ M) :
    ∃ c : Vec, let y := pull (-c) x
      (body c l).v y = (M * Real.sqrt (g.γ * a.p / a.ρ)) • d ∧
      laboratoryMach g (body c l) y = M ∧
      Interface.Gas g (body c l) y (FrontHeat.boost c a) n ∧
      Interface.Gas g (body c r) y (FrontHeat.boost c a') n ∧
      FrontHeat.Oriented g n (D + dot n c) (FrontHeat.boost c a) (FrontHeat.boost c a') ∧
      Interface.Law (body c l) (body c r) y n (D + dot n c)
        (FrontHeat.revBoth g n D a a') (FrontHeat.shockBoth g n D a a') 0 0 0 ∧
      normalMach g (body c l) y n (D + dot n c) = normalMach g l x n D ∧
      normalMach g (body c r) y n (D + dot n c) = normalMach g r x n D ∧
      grad (body c l) y = grad l x ∧ grad (body c r) y = grad r x := by
  let c := (M * Real.sqrt (g.γ * a.p / a.ρ)) • d - l.v x
  obtain ⟨hv,hm'⟩ := prescribed_vector hl hd hm
  have hl' : Interface.Gas g (body c l) (pull (-c) x) (FrontHeat.boost c a) n :=
    gas c (by rwa [pull_neg])
  have hr' : Interface.Gas g (body c r) (pull (-c) x) (FrontHeat.boost c a') n :=
    gas c (by rwa [pull_neg])
  obtain ⟨ho',_,_,hw,hs⟩ := FrontHeat.boosted ho c
  refine ⟨c,hv,hm',hl',hr',ho',?_,?_,?_,?_,?_⟩
  · rw [←hw,←hs]
    exact .front hl' hr' ho'
  · rw [normal_mach,pull_neg]
  · rw [normal_mach,pull_neg]
  · rw [grad_body,pull_neg]
  rw [grad_body,pull_neg]

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.laboratory_gas
#print axioms Kasumi.Impact.Atlas.Boost.normal_mach
#print axioms Kasumi.Impact.Atlas.Boost.prescribed_vector
#print axioms Kasumi.Impact.Atlas.Boost.laboratory_orbit
