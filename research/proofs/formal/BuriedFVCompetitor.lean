import BuriedFVPrimitive

/-! Any trajectory satisfying the conservative equations from an admissible initial row stays on exactly the same constitutive branch. No bound on competing velocities or temperatures is assumed. -/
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

open EulerRay (vel)
open PhaseDrag (lap)

structure Candidate (a : Range) (D B α z d : ℝ)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (q : ℝ → Cell) (t : ℝ) : Prop where
  time : 0 ≤ t
  box : Box a z d
  start : q 0 = phase a D B α z d
  solves : ∀ r ∈ Icc 0 t, SolveAt L hL q r

variable {D B α L hL} {q r : ℝ → Cell}
  (u : Candidate a D B α z d L hL q t)
  (v : Candidate a D B α z d L hL r t)
include u

theorem restrict {τ : ℝ} (hτ : τ ∈ Icc 0 t) :
    Candidate a D B α z d L hL q τ :=
  ⟨hτ.1,u.box,u.start,fun _ h => u.solves _ ⟨h.1,h.2.trans hτ.2⟩⟩

theorem mass_fixed (i : I) : (q t i).ρ=weight a i := by
  have he := PhaseODE.constant_ends (f:=fun r => (q r i).ρ) u.time
    (fun r hr => (u.solves r hr).mass i)
  change (q t i).ρ=(q 0 i).ρ at he
  rw [he,u.start]
  rfl

theorem link_fixed : link (q t) = SlipLink.resistance kappa 1 := by
  have he : norm2 a (centered B (q t)) ≤ norm2 a (centered B (q 0)) := by
    apply ode_norm (f:=fun r => centered B (q r)) (K:=fun r => link (q r)) u.time
      (fun _ _ => drag_law _)
    intro τ hτ i
    have h := (vel_rate L hL (u.solves τ hτ) i 1).sub_const B
    rw [mass_fixed (restrict u hτ)] at h
    unfold centered
    rw [lap_centre]
    exact h
  apply plateau_reached D B α (q t) u.box
  rwa [u.start] at he

theorem flow_relaxation :
    PhaseODE.At (weight a) (weight a) (fun s => vel (q s)) (fun s => temperatureOf (q s))
      (link (q t)) mix t := by
  have hr := local_relaxation L hL (u.solves t (right_mem_Icc.mpr u.time))
  simpa only [mass_fixed u] using hr

include v
theorem velocity_match : vel (q t)=vel (r t) := by
  have he (k : V) : col (q t) k=col (r t) k := by
    apply ode_unique (a:=a) (f:=fun s => col (q s) k) (g:=fun s => col (r s) k)
      u.time (drag_law (q t)) (by simp only [u.start,v.start])
    intro τ hτ i
    have hu := vel_rate L hL (u.solves τ hτ) i k
    have hv := vel_rate L hL (v.solves τ hτ) i k
    rw [link_fixed (restrict u hτ),mass_fixed (restrict u hτ)] at hu
    rw [link_fixed (restrict v hτ),mass_fixed (restrict v hτ)] at hv
    rw [link_fixed u]
    convert hu.sub hv using 1
    ring
  exact funext fun i => funext fun k => congrFun (he k) i

theorem temperature_match : temperatureOf (q t)=temperatureOf (r t) := by
  apply ode_unique (a:=a) (f:=fun s => temperatureOf (q s)) (g:=fun s => temperatureOf (r s))
    u.time exchange_law (by simp only [u.start,v.start])
  intro τ hτ i
  have hu := temperature_rate L hL (u.solves τ hτ) i
  have hv := temperature_rate L hL (v.solves τ hτ) i
  rw [mass_fixed (restrict u hτ)] at hu
  rw [mass_fixed (restrict v hτ)] at hv
  convert hu.sub hv using 1
  rw [heating,heating,link_fixed (restrict u hτ),link_fixed (restrict v hτ),
    velocity_match (restrict u hτ) (restrict v hτ)]
  ring

theorem candidate_unique : q t=r t :=
  fixed_recovery (fun i => (mass_fixed u i).trans (mass_fixed v i).symm)
    (velocity_match u v) (temperature_match u v)

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.restrict
#print axioms Kasumi.BuriedFV.mass_fixed
#print axioms Kasumi.BuriedFV.link_fixed
#print axioms Kasumi.BuriedFV.flow_relaxation
#print axioms Kasumi.BuriedFV.velocity_match
#print axioms Kasumi.BuriedFV.temperature_match
#print axioms Kasumi.BuriedFV.candidate_unique
