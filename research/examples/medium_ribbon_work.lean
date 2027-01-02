import medium_duo_law
import medium_range

/-! Reduction of the weak equations on a triangular material map.
The transverse modes may be nonzero throughout the fluid outside the
solid half-space. Tests still range over the whole ambient space. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open Material.Sweep (root root_cube)
open scoped RealInnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Ribbon (L : Kernel H) where
  pick : H →L[ℝ] Duo
  embed : Duo → H
  visible : Visible L lake
  triangular : Triangular L
  unit : ∀ a x, displ L (embed a) x = displ duoKernel a x
  vertical : ∀ q x, displ L q x 1 = displ duoKernel (pick q) x 1
  solid : ∀ q (x : Vec), x 0 < 0 → displ L q x = displ duoKernel (pick q) x

variable {L : Kernel H} (R : Ribbon L)

/-- At unit Jacobian the internal pressure and the external load cancel. -/
theorem triangular_pressure (h : Triangular L) (p : ℝ) (q : H) (x : Vec) :
    piola L 0 p q x = 0 := by
  have hr : root 1 = 1 := by
    apply (show Odd (3 : ℕ) from ⟨1,rfl⟩).pow_inj.mp
    rw [root_cube,one_pow]
  funext i j
  simp [piola,triangular_volume L h q x,hr,quarticPiola]

theorem ribbon_spatial (q : H) {x : Vec} (hx : x 0 < 0) :
    spatial (displ L q) x = spatial (displ duoKernel (R.pick q)) x := by
  have he : displ L q =ᶠ[𝓝 x] displ duoKernel (R.pick q) := by
    filter_upwards [(continuous_apply (0 : Axis)).continuousAt.eventually
      (gt_mem_nhds hx)] with y hy
    exact R.solid q y hy
  unfold spatial
  rw [he.fderiv_eq]

theorem ribbon_work (q w : H) :
    work L lake q w =
      (momentA lake * R.pick q 1 + momentB lake * (R.pick q 1)^3) * R.pick w 1 := by
  rw [← duo_work lake (R.pick q) (R.pick w),work,work]
  simp only [triangular_pressure R.triangular,triangular_pressure duo_triangular]
  apply congrArg₂ (· + ·)
  · simp [contract]
  · apply integral_congr_ae
    have hs : ∀ᵐ x ∂lake.shear, x ∈ lake.solid :=
      Measure.ae_smul_measure (ae_restrict_mem (lake.compact.measurableSet.inter lake.hard)) _
    filter_upwards [hs] with x hx
    have hn : x 0 < 0 := (Benchmark.under (x := x) hx.2).1.trans_lt (by norm_num)
    simp only [piola,vol,matrix,← grad_displ,ribbon_spatial R _ hn]

theorem ribbon_mass (a : Duo) (w : H) :
    ordinary L lake (R.embed a) w = ordinary duoKernel lake a (R.pick w) := by
  rw [ordinary_integral,ordinary_integral]
  apply integral_congr_ae
  filter_upwards with x
  rw [R.unit,Fin.sum_univ_three,Fin.sum_univ_three,R.vertical]
  simp [duo_value]

def carrier (a : Duo) : H := R.embed (solveMass (physical duo_visible) a)

theorem carrier_test (a : Duo) (w : H) :
    ordinary L lake (carrier R a) w = ⟪a,R.pick w⟫ := by
  rw [carrier,ribbon_mass,ordinary_integral,← physical_mass duo_visible,solve_work]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.triangular_pressure
#print axioms Kasumi.FreeBoundary.Medium.ribbon_spatial
#print axioms Kasumi.FreeBoundary.Medium.ribbon_work
#print axioms Kasumi.FreeBoundary.Medium.ribbon_mass
#print axioms Kasumi.FreeBoundary.Medium.carrier_test
