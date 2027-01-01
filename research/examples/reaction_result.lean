import reaction_modulus
import reaction_local
import reaction_map
import reaction_feedback
import reaction_contrast

/-! Two different questions. The first concerns frozen configurations
of a three-dimensional body. The second concerns the evolution of an
arbitrary finite grid with incidence, inlet and thermal coupling. -/
noncomputable section
namespace Kasumi
open MeasureTheory
open scoped NNReal

namespace FreeBoundary.Motion
variable {m : Motion} {b : Body} {c t : ℝ} {r s : ℝ≥0} {a d : m.Acc b t}

theorem frozen_response (hp : Continuous (m.pos t)) (hi : m.stressFinite b c t)
    (ha : responds hp (scaleRigidity b r) c a) (hd : responds hp (scaleRigidity b s) c d)
    (hne : s ≠ r) (he : 0 < m.stored b t) :
    a ≠ d ∧
    (∀ U : Set Coupled.Vec, IsOpen U → (∀ᵐ x ∂b.shear, m.pos t x ∉ U) →
      ∀ᵐ y ∂m.current b t, y ∈ U → a y = d y) ∧
    ∀ q : ℝ≥0, ∃! z : m.Acc b t, responds hp (scaleRigidity b q) c z := by
  refine ⟨shear_changes_response hp ha hd hne he,
    fun _ hU hs => outside_solid hp (response_difference hp ha hd) hU hs,fun q => ?_⟩
  have hq := modulus_line hp hi ha hd hne q
  exact ⟨_,hq,fun _ hz => field_unique (b := scaleRigidity b q) hp
    (fun f => (hz.2 f).trans (hq.2 f).symm)⟩

end FreeBoundary.Motion

namespace Reaction.Coupling
open Grid
variable {I R C : Type} [Fintype I] [Fintype R] [Fintype C] (a : Coupling I R C)
  {h : ℝ}

/-- Every positive compression is evaluated at the solved receiver
velocity. Tangential speeds are arbitrary. -/
def PortTrace (l : Law) (z : ℝ) :=
  ∀ b d : ℝ, ∀ hr : 0 < l.wind-z,
    let U := l.wind
    let D := U - mach (U-z)
    let f := upstream U b d
    let y := downstream U b d (U-z) hr.le
    NormalTrace.u normal y = z ∧ FrontHeat.Admissible pistonGas normal D f y ∧
    0 < FrontHeat.entropyFlux pistonGas normal D y - FrontHeat.entropyFlux pistonGas normal D f ∧
    l.shock z = l.area * FrontHeat.shock pistonGas normal D f y

theorem active_port (l : Law) (z : ℝ) : PortTrace l z := by
  intro b d hr
  dsimp only
  refine ⟨?_,piston_admissible _ _ _ hr.le,piston_entropy _ _ _ hr,(l.inlet_trace z b d hr.le).2.2⟩
  rw [receiver_speed]
  ring

theorem coupled_run (hh : 0 < h) (s : State I C) :
    ∃! p : ℕ → State I C, a.Path h s p ∧ ∀ n : ℕ,
      let u := p n
      let g := a.hot u.temp
      let w := g.midpoint hh u.x u.v
      a.E u ≤ a.E s + n*h*a.g.cap ∧
      (∀ c, s.temp c ≤ u.temp c) ∧
      a.E (p (n+1)) - a.E u + h*g.reversibleRate w = h*g.inputRate w ∧
      (∀ j, PortTrace (g.law j) (g.applyB w j)) ∧
      ∀ (z : I → ℝ) (e : ℝ), g.Covers h u.x u.v z e →
        ∀ j, (g.law j).Bracket (g.applyB w j) (g.applyB z j) ((∑ i, |g.B j i|)*e) := by
  obtain ⟨p,hp,hu⟩ := a.trajectory hh s
  refine ⟨p,⟨hp,fun n => ?_⟩,fun _ hf => hu _ hf.1⟩
  refine ⟨a.growth hh hp n,a.warming hh hp n,?_,fun _ => active_port _ _,
    fun _ _ he => Grid.enclosed _ hh he⟩
  rw [(a.advance_iff hh _ _).mp (hp.2 n)]
  exact a.energy_exact ((a.hot (p n).temp).midpoint_eq hh _ _)

end Reaction.Coupling
end Kasumi
end
#print axioms Kasumi.FreeBoundary.Motion.frozen_response
#print axioms Kasumi.Reaction.Coupling.active_port
#print axioms Kasumi.Reaction.Coupling.coupled_run
