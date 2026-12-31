import GeneralConservative
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Kinematics of a material cut. The two traces use the same oriented
normal. The Piola column and its transported components have different
jump sources. They cannot both be suppressed in general. -/
noncomputable section
namespace Kasumi.General.Contact
open Coupled Finset

theorem transverse {b : Bulk.Field} {x : X} {n : Vec} (w : ℝ)
    (hn : Face.dot n n = 1) (hr : 0 < b.ρ x) (hj : jac (b.F x) ≠ 0) :
    ∃ a, normalFlux (b.column a) x n w ≠ 0 := by
  by_contra! he
  have hi := Matrix.vecMul_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (Matrix.of (b.F x))).mpr (isUnit_iff_ne_zero.mpr hj))
  have hz : n = 0 := by
    apply hi
    dsimp only
    rw [Matrix.zero_vecMul]
    funext a
    specialize he a
    rw [normal_piola] at he
    exact (mul_eq_zero.mp he).resolve_left hr.ne'
  simp [hz, Face.dot] at hn

variable {C E I : Type*} [MeasurableSpace E] (p : Flow C E I) (s : E) (i : I)

def column (c : C) (a : Axis) :=
  normalFlux ((p.field c i).column a) (p.geo.point s) (p.geo.normal s) (p.geo.speed s)

def P (a : Axis) := p.geo.jump (p.current i (fun b => b.column a)) s
def K (j a : Axis) := p.geo.jump (p.current i (fun b => b.evolution j a)) s
def mismatch (j a : Axis) := K p s i j a + P p s i a * (p.face s i).plus.velocity j
def power := ∑ j, ∑ a, (mismatch p s i j a)^2
def weight := ∑ a, (column p s i (p.geo.minus s) a)^2

variable {k c f : ℝ} {v : Vec}

theorem normal_zero (h : (p.face s i).MaterialLaw k c f v) :
    normalFlux (p.field (p.geo.minus s) i).mass (p.geo.point s)
      (p.geo.normal s) (p.geo.speed s) = 0 ∧
    normalFlux (p.field (p.geo.plus s) i).mass (p.geo.point s)
      (p.geo.normal s) (p.geo.speed s) = 0 := by
  have l := h.left
  have r := h.right
  simp only [Flow.face, traceAt] at l r
  rw [normal_mass _ _ 0, normal_mass _ _ 0]
  simp only [Face.Trace.massFlux, traceAt, l, r, sub_self, mul_zero, and_self]

theorem identity (h : (p.face s i).MaterialLaw k c f v) (j a : Axis) :
    mismatch p s i j a =
      column p s i (p.geo.minus s) a *
      ((p.face s i).minus.velocity j - (p.face s i).plus.velocity j) := by
  obtain ⟨l,r⟩ := normal_zero p s i h
  simp only [mismatch, P, K, Geometry.jump, Flow.current, normal_evolution, l, r,
    zero_mul, column, Flow.face, traceAt]
  ring

theorem required (h : (p.face s i).MaterialLaw k c f v)
    (hm : p.mode s i = .material k c f v) :
    (p.face s i).slip * weight p s i = k * power p s i := by
  have mode : (p.face s i).mode = .material k c f v := hm
  simp only [weight, power, identity p s i h, Face.Pair.slip, mode, Face.dot,
    Pi.sub_apply, mul_assoc, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  ring

theorem weight_pos (l : (p.face s i).Laws)
    (hj : jac ((p.field (p.geo.minus s) i).F (p.geo.point s)) ≠ 0) :
    0 < weight p s i := by
  obtain ⟨a,ha⟩ := transverse (b := p.field (p.geo.minus s) i) (x := p.geo.point s)
    (n := p.geo.normal s) (p.geo.speed s) l.unit l.positive_minus hj
  exact sum_pos' (fun j _ => sq_nonneg _) ⟨a, mem_univ _, sq_pos_of_ne_zero ha⟩

theorem slip_measure (l : (p.face s i).Laws)
    (hm : p.mode s i = .material k c f v)
    (hj : jac ((p.field (p.geo.minus s) i).F (p.geo.point s)) ≠ 0) :
    (p.face s i).slip = k * power p s i / weight p s i := by
  have h := l.transmission
  rw [show (p.face s i).mode = .material k c f v from hm] at h
  exact (eq_div_iff (weight_pos _ _ _ l hj).ne').mpr (required p s i h hm)

theorem locked_velocity (l : (p.face s i).Laws)
    (hm : p.mode s i = .material k c f v)
    (hj : jac ((p.field (p.geo.minus s) i).F (p.geo.point s)) ≠ 0)
    (hp : ∀ a, P p s i a = 0) (hk : ∀ j a, K p s i j a = 0) :
    (p.face s i).plus.velocity = (p.face s i).minus.velocity ∧
      (p.face s i).slip = 0 := by
  have h := l.transmission
  rw [show (p.face s i).mode = .material k c f v from hm] at h
  obtain ⟨a,ha⟩ := transverse (b := p.field (p.geo.minus s) i) (x := p.geo.point s)
    (n := p.geo.normal s) (p.geo.speed s) l.unit l.positive_minus hj
  constructor
  · funext j
    have e := (identity p s i h j a).symm
    rw [mismatch, hp, hk, zero_mul, add_zero] at e
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ha)).symm
  · simp [slip_measure p s i l hm hj, power, mismatch, hp, hk]

theorem solid_fluid_source (l : (p.face s i).Laws)
    (hj : jac ((p.field (p.geo.minus s) i).F (p.geo.point s)) ≠ 0)
    (hz : (p.field (p.geo.plus s) i).F (p.geo.point s) = 0) :
    ∃ a, P p s i a ≠ 0 := by
  obtain ⟨a,ha⟩ := transverse (b := p.field (p.geo.minus s) i) (x := p.geo.point s)
    (n := p.geo.normal s) (p.geo.speed s) l.unit l.positive_minus hj
  have h : column p s i (p.geo.plus s) a = 0 := by
    simp [column, normal_piola, hz]
  refine ⟨a,?_⟩
  change column p s i (p.geo.plus s) a - column p s i (p.geo.minus s) a ≠ 0
  rw [h, zero_sub, neg_ne_zero]
  exact ha

theorem restriction [Fintype C] [Fintype I] (l : Solution p) (h : Compatible p) :
    ∀ᵐ z ∂p.geo.surface, ∀ k c f v, p.mode z i = .material k c f v →
      jac ((p.field (p.geo.minus z) i).F (p.geo.point z)) ≠ 0 →
      (p.face z i).plus.velocity = (p.face z i).minus.velocity ∧ (p.face z i).slip = 0 := by
  have hp : ∀ᵐ z ∂p.geo.surface, ∀ a, P p z i a = 0 :=
    Filter.eventually_all.mpr (fun a => h.columns i a)
  have hk : ∀ᵐ z ∂p.geo.surface, ∀ j a, K p z i j a = 0 :=
    Filter.eventually_all.mpr (fun j => Filter.eventually_all.mpr (fun a => h.matrix i j a))
  filter_upwards [l.transmission, hp, hk] with z hz pz kz
  exact fun _ _ _ _ hm hj => locked_velocity p z i (hz i) hm hj pz kz

end Kasumi.General.Contact
#print axioms Kasumi.General.Contact.transverse
#print axioms Kasumi.General.Contact.normal_zero
#print axioms Kasumi.General.Contact.identity
#print axioms Kasumi.General.Contact.required
#print axioms Kasumi.General.Contact.weight_pos
#print axioms Kasumi.General.Contact.slip_measure
#print axioms Kasumi.General.Contact.locked_velocity
#print axioms Kasumi.General.Contact.solid_fluid_source
#print axioms Kasumi.General.Contact.restriction
