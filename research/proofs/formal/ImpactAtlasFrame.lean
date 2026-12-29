import ImpactAtlasBulk

/-! The co-normal is taken from the actual cutting graph. An instantaneous
switch is allowed where conservative states, including elastic storage,
match. Spatial fluxes need not match on such a time slice. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Flow
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

def space (g : Graph) (x : X) : Vec := fun j => dx j.succ (level g) x
def speed (g : Graph) (x : X) := -dx 0 (level g) x
def through (g : Graph) (x : X) (C : Current) := Wedge.work (level g) C x
def transfer (g : Graph) (x : X) (l r : Body) (q : Qty) :=
  through g x (row r q) - through g x (row l q)

structure Frame (g : Graph) (x : X) (n : Vec) (D a : ℝ) : Prop where
  area : 0 < a
  unit : dot n n = 1
  spatial : ∀ j, space g x j = a * n j
  temporal : speed g x = a * D

structure Instant (g : Graph) (x : X) (l r : Body) : Prop where
  clock : space g x = 0
  density : r.ρ x = l.ρ x
  velocity : r.v x = l.v x
  caloric : r.e x = l.e x
  stored : r.W (r.F x) = l.W (l.F x)

variable {g : Graph} {x : X} {l r : Body} {n : Vec} {D a : ℝ}

theorem vector_normal (g : Graph) (x : X) (C : Current) :
    through g x C = Interface.normal C x (space g x) (speed g x) := by
  simp only [through,Wedge.work,Interface.normal,Fin.sum_univ_succ (f := fun k : Slot =>
    C k x * dx k (level g) x),space,speed,Finset.mul_sum]
  simp only [Fin.sum_univ_three]
  ring

theorem area_normal (h : Frame g x n D a) (C : Current) :
    through g x C = a * Interface.normal C x n D := by
  simp only [vector_normal,Interface.normal,h.spatial,h.temporal,mul_sub,Finset.mul_sum,mul_assoc]

theorem clock_normal (h : space g x = 0) (C : Current) :
    through g x C = -(speed g x * C 0 x) := by
  simp [vector_normal,Interface.normal,h]

theorem clock_transfer (h : Instant g x l r) :
    transfer g x l r .mass = 0 ∧ (∀ j, transfer g x l r (.impulse j) = 0) ∧
    transfer g x l r .energy = 0 ∧ transfer g x l r .caloric = 0 := by
  have hk : kinetic r x = kinetic l x := by simp [kinetic,h.velocity]
  simp [transfer,row,clock_normal h.clock,total_formula,momentum,traction,thermal,mass,
    h.density,h.velocity,h.caloric,h.stored,hk]

theorem weight_pos (g : Graph) (x : X) (h : space g x ≠ 0) :
    0 < dot (space g x) (space g x) := by
  obtain ⟨i,hi⟩ : ∃ i, space g x i ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

theorem frame_exists (g : Graph) (x : X) (h : space g x ≠ 0) :
    ∃ n D a, Frame g x n D a := by
  let a := Real.sqrt (dot (space g x) (space g x))
  have h₁ := weight_pos g x h
  have ha : 0 < a := Real.sqrt_pos.mpr h₁
  have he : a^2 = dot (space g x) (space g x) := Real.sq_sqrt h₁.le
  refine ⟨fun j => space g x j / a,speed g x / a,a,ha,?_,
    fun j => (mul_div_cancel₀ _ ha.ne').symm,(mul_div_cancel₀ _ ha.ne').symm⟩
  simp only [dot,div_mul_div_comm,←Finset.sum_div]
  change dot (space g x) (space g x) / (a*a) = 1
  rw [←pow_two,he,div_self h₁.ne']

end Kasumi.Impact.Atlas.Flow
#print axioms Kasumi.Impact.Atlas.Flow.vector_normal
#print axioms Kasumi.Impact.Atlas.Flow.area_normal
#print axioms Kasumi.Impact.Atlas.Flow.clock_normal
#print axioms Kasumi.Impact.Atlas.Flow.clock_transfer
#print axioms Kasumi.Impact.Atlas.Flow.weight_pos
#print axioms Kasumi.Impact.Atlas.Flow.frame_exists
