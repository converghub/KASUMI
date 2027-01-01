import medium_observe
import medium_trace
import medium_metric

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coercivity with the unmodified material mass. -/
theorem bare_iff (L : Kernel H) (b : Body) :
    (∃ I : Inertia L b, I.weight = 0) ↔ FiniteDimensional ℝ H ∧ Visible L b := by
  constructor
  · rintro ⟨I,h⟩
    have hb (v : H) : I.c * ‖v‖^2 ≤ massForm L b v v - ⟪v,v⟫ := by
      simpa [h,sub_eq_add_neg] using I.lower v
    exact ⟨finite_of_mass_floor L b I.pos hb,visible_of_mass_floor L b I.pos hb⟩
  · rintro ⟨h,hv⟩
    obtain ⟨c,hc,he⟩ := mass_floor_of_visible L b hv
    exact ⟨⟨0,le_rfl,c,hc,fun v => by simpa [sub_eq_add_neg] using he v⟩,rfl⟩

def physical [FiniteDimensional ℝ H] {L : Kernel H} {b : Body} (h : Visible L b) : Inertia L b :=
  ((bare_iff L b).mpr ⟨inferInstance,h⟩).choose

theorem physical_zero [FiniteDimensional ℝ H] {L : Kernel H} {b : Body} (h : Visible L b) :
    (physical h).weight = 0 := ((bare_iff L b).mpr ⟨inferInstance,h⟩).choose_spec

theorem physical_mass [FiniteDimensional ℝ H] {L : Kernel H} {b : Body} (h : Visible L b)
    (v w : H) : bilinear (physical h) v w =
      ∫ x, (∑ i, displ L v x i * displ L w x i) ∂b.mass := by
  rw [mass_formula,physical_zero,zero_mul,zero_add]

variable {L : Kernel H} {b : Body} (I : Inertia L b) (r : ℝ≥0)

def addMass : Inertia L b where
  weight := I.weight + r
  nonneg := add_nonneg I.nonneg r.coe_nonneg
  c := I.c
  pos := I.pos
  lower v := by
    have hh : 0 ≤ (r:ℝ) * ⟪v,v⟫ := mul_nonneg r.coe_nonneg real_inner_self_nonneg
    linarith only [hh,I.lower v]

theorem shifted (v w : H) :
    bilinear (addMass I r) v w = bilinear I v w + (r:ℝ) * ⟪v,w⟫ := by
  unfold bilinear
  simp only [addMass]
  ring

variable [CompleteSpace H]

theorem inverse_shift (z : H) :
    solveMass (addMass I r) z - solveMass I z =
      solveMass (addMass I r) (-((r:ℝ) • solveMass I z)) := by
  apply solve_unique
  intro w
  rw [← op_apply,map_sub,ContinuousLinearMap.sub_apply,op_apply,op_apply,
    solve_work,shifted,solve_work,inner_neg_left,real_inner_smul_left]
  ring

theorem inverse_delta (z : H) :
    ‖solveMass (addMass I r) z - solveMass I z‖ ≤ (r:ℝ) / I.c * ‖solveMass I z‖ := by
  rw [inverse_shift]
  refine (solve_bound _ _).trans ?_
  simp only [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg r.coe_nonneg,addMass]
  exact le_of_eq (by ring)

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.bare_iff
#print axioms Kasumi.FreeBoundary.Medium.physical_zero
#print axioms Kasumi.FreeBoundary.Medium.physical_mass
#print axioms Kasumi.FreeBoundary.Medium.shifted
#print axioms Kasumi.FreeBoundary.Medium.inverse_shift
#print axioms Kasumi.FreeBoundary.Medium.inverse_delta
