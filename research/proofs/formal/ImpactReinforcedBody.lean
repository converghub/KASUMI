import ImpactAtlasSystem

/-! Changing the elastic material on all solids. Equality of energy and
first Piola stress is required only along the realized histories, including
the continuations used for the fluxes. No equality of second derivatives
or off-history values is required. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

structure Material where
  W : Mat → ℝ
  P : Mat → Mat
  potential : Potential W P

def body (S : Material) (b : Body) : Body :=
  { b with W := if b.solid then S.W else b.W, P := if b.solid then S.P else b.P }

def Agreement (S : Material) (b : Body) :=
  b.solid = true → ∀ x : X, S.W (b.F x) = b.W (b.F x) ∧ S.P (b.F x) = b.P (b.F x)

variable {S : Material} {b : Body} {x : X}

theorem fluid_unchanged (S : Material) (hb : b.solid = false) : body S b = b := by
  rw [body,if_neg (by simp [hb]),if_neg (by simp [hb])]

theorem potential (S : Material) (h : Potential b.W b.P) :
    Potential (body S b).W (body S b).P := by
  cases hb : b.solid
  · rwa [fluid_unchanged S hb]
  simpa only [body,hb,if_true] using S.potential

theorem values (h : Agreement S b) (x : X) :
    (body S b).W ((body S b).F x) = b.W (b.F x) ∧
    (body S b).P ((body S b).F x) = b.P (b.F x) := by
  cases hb : b.solid
  · rw [fluid_unchanged S hb]
    exact ⟨rfl,rfl⟩
  simpa only [body,hb,if_true] using h hb x

theorem stress_eq (h : Agreement S b) : stress (body S b) = stress b := by
  funext z i j
  rw [stress,(values h z).2]
  rfl

theorem momentum_eq (h : Agreement S b) : momentum (body S b) = momentum b := by
  unfold momentum traction
  rw [stress_eq h]
  rfl

theorem total_eq (h : Agreement S b) : total (body S b) = total b := by
  funext k z
  rw [total,(values h z).1,momentum_eq h]
  rfl

theorem row_eq (h : Agreement S b) (q : Flow.Qty) : Flow.row (body S b) q = Flow.row b q := by
  cases q with
  | impulse i => exact congrFun (momentum_eq h) i
  | energy => exact total_eq h
  | _ => rfl

theorem regular (h : Agreement S b) (hr : Regular b x) : Regular (body S b) x := by
  refine ⟨potential S hr.potential,hr.velocity,hr.deform,hr.m,?_,hr.u,?_⟩
  · rw [momentum_eq h]
    exact hr.p
  rw [total_eq h]
  exact hr.e

theorem equations (h : Agreement S b) {f : Vec} {s : ℝ} (he : Equations b x f s) :
    Equations (body S b) x f s := by
  refine ⟨regular h he.toRegular,he.density,he.shear,he.volume,he.continuity,?_,?_,he.kinematics⟩
  · rw [momentum_eq h]
    exact he.impulse
  rw [total_eq h]
  exact he.energy

variable {I : Type}

def state (S : Material) (m : Flow.State I) : Flow.State I :=
  { m with phase := fun i => body S (m.phase i) }

def Fits (S : Material) (m : Flow.State I) := ∀ i, Agreement S (m.phase i)

variable {m : Flow.State I}

theorem flux_eq (h : Fits S m) (i : I) (q : Flow.Qty) :
    Flow.flux i q (state S m) = Flow.flux i q m :=
  row_eq (h i) q

variable [Fintype I]

theorem source_eq (S : Material) (m : Flow.State I) (i : I) (q : Flow.Qty) :
    Flow.source i q (state S m) = Flow.source i q m := by
  cases q <;> rfl

theorem interior (h : Fits S m) (h₀ : Flow.Interior m x) : Flow.Interior (state S m) x :=
  ⟨⟨h₀.1.pairs,h₀.1.exchange,fun i => equations (h i) (h₀.1.eqs i)⟩,h₀.2⟩

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.fluid_unchanged
#print axioms Kasumi.Impact.Atlas.Reinforced.potential
#print axioms Kasumi.Impact.Atlas.Reinforced.values
#print axioms Kasumi.Impact.Atlas.Reinforced.stress_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.momentum_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.total_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.row_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.regular
#print axioms Kasumi.Impact.Atlas.Reinforced.equations
#print axioms Kasumi.Impact.Atlas.Reinforced.flux_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.source_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.interior
