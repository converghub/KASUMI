import ImpactEntropyFlux

/-! Pointwise agreement with the stiffened equations of state, including
the material tag, temperature, specific internal energy and the two
velocity components. At the elastic wave the supplied entropy reference
is unchanged. This statement uses the same convention at ties as the
volume integral. -/
noncomputable section
namespace Kasumi.Impact
open Coupled Wedge

namespace Entropy

def GasState (g : StiffPhase.EOS) (B : Body) (z : X) (η : ℝ) : Prop :=
  ∃ x : Jump.Gas, B.solid = false ∧ B.ρ z = x.ρ ∧ B.v z = axial x.u x.v ∧
    B.p z = StiffPhase.p g x ∧ B.e z = StiffPhase.e g x ∧
    B.θ z = StiffPhase.temp g x ∧ η = StiffPhase.s g x

def SolidState (a : Solid.Material) (B : Body) (z : X) : Prop :=
  B.solid = true ∧ 0 < jac (B.F z) ∧ B.ρ z * jac (B.F z) = a.ρ ∧
    B.θ z = a.e ∧ B.e z = Solid.caloric a (jac (B.F z))

theorem gas_state {g : StiffPhase.EOS} {B : Body} {z : X} (x : Jump.Gas)
    (hf : B.solid = false) (hr : B.ρ z = x.ρ) (hv : B.v z = axial x.u x.v)
    (hp : B.p z = x.p - g.pInf)
    (he : B.e z = (x.p / (g.γ - 1) + g.pInf) / x.ρ + g.q)
    (ht : B.θ z = x.p / ((g.γ - 1) * x.ρ) / g.cv) :
    GasState g B z (specific g B z) := by
  refine ⟨x,hf,hr,hv,hp,?_,ht,?_⟩
  · rw [he,add_div,div_div]
    rfl
  rw [specific,hp,sub_add_cancel,hr]
  rfl

theorem branch_state (a : Fluid) (u : ℝ) (f : Scalar) (z : X) :
    GasState a.g (Pulse.branch a u f) z (specific a.g (Pulse.branch a u f) z) :=
  gas_state ⟨a.ρ,a.P,u,f z,a.density,a.P_pos⟩ rfl rfl rfl rfl rfl rfl

theorem solid_state (a : Solid.Material) {v : ℝ} (hv : v < a.c) (z : X) :
    SolidState a (Solid.body a v) z := by
  obtain ⟨hj,hm⟩ := Solid.mass_jac a hv z
  refine ⟨rfl,hj,hm,rfl,?_⟩
  simp only [Solid.body,Solid.uniaxial_jac]

theorem track_state (i : Incident) (b : Load) (f : ℝ → ℝ) (x t : ℝ) (l r : Line)
    {z : X} (ht : t < z 0) :
    let B := (i.track b f x t l r).atPoint z
    GasState i.a.g B z (specific i.a.g B z) := by
  dsimp only
  rw [Incident.track]
  split
  · exact branch_state i.post _ _ _
  simp only [Incident.packet,Row.atPoint,Row.east]
  split
  · rename_i hz
    split
    · exact branch_state i.post _ _ _
    rw [Incident.middle]
    split
    · rename_i h
      rw [Incident.tip,if_pos h,path_pos] at hz
      have hc := Fan.C_pos i.post i.v (i.range b) (s := Fan.xi x t z)
        ((div_le_iff₀ (sub_pos.mpr ht)).mpr (by linarith only [hz]))
      exact gas_state ⟨_,_,Fan.v i.post i.v (Fan.xi x t z),
        f (Fan.Shear.label i.post i.v x t z),Fan.rho_pos i.post i.v hc,Fan.P_pos i.post i.v hc⟩
          rfl rfl rfl rfl rfl rfl
    exact branch_state i.post _ _ _
  rw [←i.out_g b]
  exact branch_state (i.out b) _ _ _

theorem state_positive {g : StiffPhase.EOS} {B : Body} {z : X} {η : ℝ}
    (h : GasState g B z η) :
    0 < B.ρ z ∧ 0 < B.θ z ∧ 0 < B.p z + g.pInf ∧ B.solid = false := by
  obtain ⟨x,hf,hr,_,hp,_,ht,_⟩ := h
  rw [hr,ht,hp,StiffPhase.effective]
  exact ⟨x.density,(StiffPhase.positive g x).1,x.pressure,hf⟩

end Entropy

namespace Window
open Entropy

variable {S : Stack} (w : Window S) (h : S.Oriented)

include h

theorem thermodynamics (s : ℝ) (z : X) :
    match S.material z with
    | .gas => GasState S.gas.a.g (w.field z) z (w.specificEntropy s z)
    | .liquid => GasState S.liquid.g (w.field z) z (w.specificEntropy s z)
    | .solid => SolidState S.solid (w.field z) z ∧ w.specificEntropy s z = s := by
  unfold specificEntropy Stack.response
  by_cases h₀ : z 0 ≤ S.arrive
  · by_cases h₁ : z 0 ≤ 0
    · simp only [field,Stack.material,if_pos h₀,if_pos h₁,before,Row.atPoint,Row.east,still_pos]
      split_ifs <;> first
        | exact branch_state S.gas.post _ _ _
        | exact branch_state S.gas.a _ _ _
        | exact branch_state S.liquid _ _ _
        | exact ⟨solid_state _ S.solid.speed z,rfl⟩
    have hg := track_state S.gas S.liquid.load S.gasSignal 0 0 (still w.left)
      (path 0 0 S.water.v) (lt_of_not_ge h₁)
    simp only [field,Stack.material,if_pos h₀,if_neg h₁,during,Row.atPoint,Row.east,
      w.gas_ends.2.1,still_pos,path_pos,sub_zero,zero_add]
    split_ifs <;> first
      | exact hg
      | exact branch_state S.water.post _ _ _
      | exact branch_state S.liquid _ _ _
      | exact ⟨solid_state _ S.solid.speed z,rfl⟩
  have ht := lt_of_not_ge h₀
  have hg := track_state S.gas S.liquid.load S.gasSignal 0 0 (still w.left)
    (path 0 0 S.water.v) (S.time_pos.trans ht)
  have hl := track_state S.water S.load S.liquidSignal S.depth S.arrive
    (path 0 0 S.water.v) (path S.depth S.arrive S.speed) ht
  simp only [field,Stack.material,if_neg h₀,after,solid,Row.atPoint,Row.east,
    w.gas_ends.2.1,(liquid_ends (S := S)).2.1,path_pos,sub_zero,zero_add]
  split_ifs <;> first
    | exact hg
    | exact hl
    | exact ⟨solid_state _ h z,rfl⟩
    | exact ⟨solid_state _ S.solid.speed z,rfl⟩

theorem field_positive (z : X) :
    0 < (w.field z).ρ z ∧ 0 < (w.field z).θ z ∧
      ((w.field z).solid = true ↔ S.material z = .solid) := by
  have k := w.thermodynamics h 0 z
  cases he : S.material z <;> rw [he] at k
  · obtain ⟨hr,ht,_,hf⟩ := state_positive k
    simp [hr,ht,hf]
  · obtain ⟨hr,ht,_,hf⟩ := state_positive k
    simp [hr,ht,hf]
  obtain ⟨⟨hf,hj,hm,ht,_⟩,_⟩ := k
  have hr : 0 < (w.field z).ρ z := pos_of_mul_pos_left
    (S.solid.density.trans_eq hm.symm) hj.le
  simp [hr,ht,hf,S.solid.warm]

end Window
end Kasumi.Impact
#print axioms Kasumi.Impact.Entropy.gas_state
#print axioms Kasumi.Impact.Entropy.branch_state
#print axioms Kasumi.Impact.Entropy.solid_state
#print axioms Kasumi.Impact.Entropy.track_state
#print axioms Kasumi.Impact.Entropy.state_positive
#print axioms Kasumi.Impact.Window.thermodynamics
#print axioms Kasumi.Impact.Window.field_positive
