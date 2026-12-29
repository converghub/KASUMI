import ImpactBoostMap

/-! A common inertial translation preserves each interface constructor.
The force load is fixed and its work acquires exactly the translated
velocity dotted with the load. No choice of unit normal is needed for
the rank-one or mass identities. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine Finset

variable (c : Vec) {l r : Body} {x : X} {n : Vec} {D : ℝ}

theorem force_body (x : X) (b : Body) (n : Vec) :
    Interface.force (body c b) x n = Interface.force b (pull c x) n := by
  funext i
  rw [Interface.force,stress_body]
  rfl

theorem rate_body (x : X) (b : Body) (n : Vec) (D : ℝ) :
    Interface.rate (body c b) x n (D + dot n c) = Interface.rate b (pull c x) n D := by
  simp only [Interface.rate,body,Function.comp_apply,Contact.dot_add,add_sub_add_right_eq_sub]

theorem mass_normal (x : X) (b : Body) (n : Vec) (D : ℝ) :
    Piola.normalFlux (mass (body c b)) n (D + dot n c) x =
      Piola.normalFlux (mass b) n D (pull c x) := by
  rw [Piola.mass_normal,Piola.mass_normal]
  exact rate_body c x b n D

theorem column_normal (x : X) (b : Body) (n : Vec) (D : ℝ) (k : Axis) :
    Piola.normalFlux (Piola.column (body c b) k) n (D + dot n c) x =
      Piola.normalFlux (Piola.column b k) n D (pull c x) := by
  rw [Piola.column_normal,Piola.column_normal]
  rfl

theorem rank_one {k : Axis} (h : Piola.RankOne l r n D (pull c x) k) :
    Piola.RankOne (body c l) (body c r) n (D + dot n c) x k := by
  intro i
  rw [mass_normal,column_normal]
  simp only [body,Function.comp_apply,Pi.add_apply,add_sub_add_right_eq_sub]
  exact h i

theorem piola_jump {k : Axis} (h : Piola.Jump l r n D (pull c x) k) :
    Piola.Jump (body c l) (body c r) n (D + dot n c) x k := by
  refine ⟨by rw [column_normal,column_normal,h.1], fun i => ?_⟩
  have hi := h.2 i
  rw [Piola.evolution_normal,Piola.evolution_normal,h.1] at hi
  simp only [Piola.evolution_normal,mass_normal,column_normal,h.1]
  simp only [body,Function.comp_apply,Pi.add_apply]
  linarith only [hi]

theorem trace_body (x : X) (b : Body) :
    Seam.state (body c b) x = Contact.translate (Seam.state b (pull c x)) c := by
  rw [Seam.state,stress_body]
  rfl

theorem gas {g : StiffPhase.EOS} {b : Body} {a : NormalTrace.State Axis}
    (h : Interface.Gas g b (pull c x) a n) :
    Interface.Gas g (body c b) x (FrontHeat.boost c a) n := by
  refine ⟨h.fluid,h.density,?_,h.pressure,h.energy,h.unloaded,fun i => ?_,h.adiabatic⟩
  · exact congrArg (· + c) h.velocity
  rw [force_body]
  exact h.inviscid i

theorem solid_trace {B : Body} {u : Interface.Caloric} {a : ℝ}
    (h : Interface.SolidState B (pull c x) n u a) :
    Interface.SolidState (body c B) x n u a := by
  refine ⟨h.solid,h.density,h.orientation,h.temperature,h.energy,h.thermal,h.pressure,
    h.adiabatic,?_⟩
  unfold Interface.viscousForce
  simp only [grad_body]
  exact h.inviscid

theorem solid_front {u : Interface.Caloric} {a b : ℝ}
    (h : Interface.SolidFront l r (pull c x) n D u a b) :
    Interface.SolidFront (body c l) (body c r) x n (D + dot n c) u a b := by
  refine ⟨solid_trace c h.left,solid_trace c h.right,h.potential,h.commonW,h.commonP,
    h.massReference,h.direction,?_,?_,fun i k => ?_,fun i => ?_,h.hugoniot,?_⟩
  · rw [rate_body]
    exact h.crossing
  · rw [rate_body,rate_body]
    exact h.mass
  · rw [rate_body]
    simp only [body,Pi.add_apply,add_sub_add_right_eq_sub]
    exact h.hadamard i k
  · rw [rate_body]
    simp only [body,Pi.add_apply,add_sub_add_right_eq_sub]
    exact h.impulse i
  rw [rate_body]
  exact h.entropy

theorem friction_body (x : X) (B : Interface.Boundary) (l r : Body) :
    Interface.friction B (body c l) (body c r) x = Interface.friction B l r (pull c x) := by
  simp only [Interface.friction,body,Function.comp_apply,add_sub_add_right_eq_sub]

theorem sliding_body (x : X) (B : Interface.Boundary) (l r : Body) :
    Interface.sliding B (body c l) (body c r) x = Interface.sliding B l r (pull c x) := by
  rw [Interface.sliding,friction_body]
  simp only [Interface.sliding,body,add_sub_add_right_eq_sub]

theorem slide {B : Interface.Boundary} (h : Interface.Slide B l r (pull c x) n D) :
    Interface.Slide B (body c l) (body c r) x n (D + dot n c) := by
  refine ⟨h.densityL,h.densityR,h.warmL,h.warmR,?_,?_,fun i => ?_,fun i => ?_,?_,?_⟩
  · simp only [body,Contact.dot_add,h.left]
  · simp only [body,Contact.dot_add,h.right]
  · rw [force_body,friction_body]
    exact h.tangent i
  · rw [force_body,force_body]
    exact h.pressure i
  · rw [sliding_body]
    exact h.heatL
  rw [sliding_body]
  exact h.heatR

theorem capillary_power (n : Vec) (D γ κ : ℝ) :
    Interface.surfacePower D γ κ + dot (Interface.capillary n γ κ) c =
      Interface.surfacePower (D + dot n c) γ κ := by
  simp only [Interface.surfacePower,Interface.capillary,dot,mul_add,mul_sum,mul_assoc]

theorem law {w s j : ℝ} {f : Vec} {e : ℝ}
    (h : Interface.Law l r (pull c x) n D w s j f e) :
    Interface.Law (body c l) (body c r) x n (D + dot n c) w s j f (e + dot f c) := by
  have hz : (0 : ℝ) + dot (0 : Vec) c = 0 := by simp [dot]
  cases h with
  | pass a b =>
    rw [hz]
    exact .pass (by rw [trace_body,trace_body,a]) b
  | front a b h =>
    obtain ⟨ho,_,_,hw,hs⟩ := FrontHeat.boosted h c
    rw [hz,←hw,←hs]
    exact .front (gas c a) (gas c b) ho
  | @surface F a b hn hw h =>
    rw [capillary_power,←(Contact.invariant h c).2.2]
    refine .surface (F := Contact.boost F c) ?_ ?_ hn ?_ (Contact.boost_law h c)
    · rw [trace_body,a]
      rfl
    · rw [trace_body,b]
      rfl
    simp only [Contact.boost,Contact.dot_add,hn,hw]
  | @solid u a b h =>
    rw [hz]
    have t := Interface.Law.solid (solid_front c h)
    simp only [Interface.isentropic,Interface.heating,rate_body] at t ⊢
    exact t
  | slide h =>
    rw [capillary_power,←sliding_body]
    exact .slide (slide c h)

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.force_body
#print axioms Kasumi.Impact.Atlas.Boost.rate_body
#print axioms Kasumi.Impact.Atlas.Boost.mass_normal
#print axioms Kasumi.Impact.Atlas.Boost.column_normal
#print axioms Kasumi.Impact.Atlas.Boost.rank_one
#print axioms Kasumi.Impact.Atlas.Boost.piola_jump
#print axioms Kasumi.Impact.Atlas.Boost.trace_body
#print axioms Kasumi.Impact.Atlas.Boost.gas
#print axioms Kasumi.Impact.Atlas.Boost.solid_trace
#print axioms Kasumi.Impact.Atlas.Boost.solid_front
#print axioms Kasumi.Impact.Atlas.Boost.friction_body
#print axioms Kasumi.Impact.Atlas.Boost.sliding_body
#print axioms Kasumi.Impact.Atlas.Boost.slide
#print axioms Kasumi.Impact.Atlas.Boost.capillary_power
#print axioms Kasumi.Impact.Atlas.Boost.law
