import free_rigidity

/-! Existence and uniqueness for arbitrary internal partitions of a compact
regular closed region. The initial velocity and applied pressure are fixed
data. Every possible competing motion is tested in the same weak system. -/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled hiding elastic
open Set MeasureTheory
open scoped Pointwise

variable {m : Motion} {b : Body} {s c t T : ℝ}

theorem positive_before (hp : 0 < dilation c T) (ht : t ∈ Icc 0 T) :
    0 < dilation c t := by
  unfold dilation at *
  rcases le_total 0 c with h|h
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg h ht.1)
  · exact hp.trans_le (add_le_add_left (mul_le_mul_of_nonpos_left ht.2 h) _)

namespace Motion

namespace Solution
theorem shorten (h : m.Solution b c T) (hs : s ≤ T) : m.Solution b c s where
  regular u hu := h.regular u ⟨hu.1,hu.2.trans hs⟩
  mass u hu := h.mass u ⟨hu.1,hu.2.trans hs⟩
  momentum u hu := h.momentum u ⟨hu.1,hu.2.trans hs⟩
  energy u hu := h.energy u ⟨hu.1,hu.2.trans hs⟩
  start := h.start
  speed := h.speed

/-- The result is pointwise, including all material labels at boundaries. -/
theorem particle (h : m.Solution b c T)
    (ht : t ∈ Icc 0 T) (hp : 0 < dilation c t) {x : Vec} (hx : x ∈ b.region) :
    m.pos t x = dilation c t • x ∧ m.vel t x = c • x := by
  have k := h.shorten ht.2
  have hv (s) (hs : s ∈ Icc 0 t) :=
    k.toBalance.velocity_law (fun _ => positive_before hp) (k.initial_gap ht.1) hs hx
  have hh (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun r => m.pos r x) (rate c s • m.pos s x) s := by
    rw [← hv s hs]
    exact (k.regular _ hs).kinematic x hx
  have hi := right_mem_Icc.mpr ht.1
  have he := follow (fun _ => positive_before hp) hh hi
  rw [h.start x hx] at he
  refine ⟨he,?_⟩
  rw [hv t hi,he,smul_smul,rate,div_mul_cancel₀ _ hp.ne']

theorem gradient (h : m.Solution b c T)
    (ht : t ∈ Icc 0 T) (hp : 0 < dilation c t) :
    ∀ᵐ x ∂b.vol, m.F t x = dilation c t • eye ∧ m.J t x = dilation c t ^ 3 := by
  have hh := gradient_of_eq (h.regular _ ht) (r := dilation c t)
    (fun _ hx => (h.particle ht hp hx).1)
  filter_upwards [hh] with x hx
  refine ⟨hx,?_⟩
  rw [J,hx,← radial_gradient c t x]
  exact radial_jac c t x

theorem interior_gradient (h : m.Solution b c T)
    (ht : t ∈ Icc 0 T) (hp : 0 < dilation c t) {x : Vec} (hx : x ∈ interior b.region) :
    m.F t x = dilation c t • eye := by
  have he : m.pos t =ᶠ[nhds x] (radial c).pos t := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy using (h.particle ht hp hy).1
  rw [← radial_gradient c t x]
  funext i j
  exact congrArg (fun D : Vec →L[ℝ] Vec => D (Pi.single j 1) i) (he.fderiv_eq (𝕜 := ℝ))

theorem image (h : m.Solution b c T) (ht : t ∈ Icc 0 T)
    (hp : 0 < dilation c t) {S : Set Vec} (hS : S ⊆ b.region) :
    m.pos t '' S = dilation c t • S :=
  Set.image_congr fun _ hx => (h.particle ht hp (hS hx)).1

theorem injective (h : m.Solution b c T) (ht : t ∈ Icc 0 T)
    (hp : 0 < dilation c t) : InjOn (m.pos t) b.region := by
  intro x hx y hy e
  rw [(h.particle ht hp hx).1,(h.particle ht hp hy).1] at e
  exact (Homeomorph.smulOfNeZero (α := Vec) _ hp.ne').injective e

/-- In particular S may be one of the three phases, any portion of the
solid, or any supplied free surface. It need not be a graph or measurable. -/
theorem shape (h : m.Solution b c T) (ht : t ∈ Icc 0 T)
    (hp : 0 < dilation c t) {S : Set Vec} (hS : S ⊆ b.region) :
    frontier (m.pos t '' S) = m.pos t '' frontier S ∧
    volume (m.pos t '' S) = ENNReal.ofReal (dilation c t ^ 3) * volume S := by
  have hs := frontier_subset_closure.trans (closure_minimal hS b.compact.isClosed)
  rw [h.image ht hp hS,h.image ht hp hs]
  constructor
  · exact ((Homeomorph.smulOfNeZero (α := Vec) _ hp.ne').image_frontier S).symm
  · simpa [Vec,Axis,Module.finrank_pi] using
      Measure.addHaar_smul_of_nonneg (volume : Measure Vec) hp.le S

/-- The intersection of two moving boundaries uses the same material labels. -/
theorem interface (h : m.Solution b c T) (ht : t ∈ Icc 0 T)
    (hp : 0 < dilation c t) {S U : Set Vec} (hS : S ⊆ b.region) (hU : U ⊆ b.region) :
    frontier (m.pos t '' S) ∩ frontier (m.pos t '' U) = m.pos t '' (frontier S ∩ frontier U) := by
  rw [(h.shape ht hp hS).1,(h.shape ht hp hU).1]
  have hs := frontier_subset_closure.trans (closure_minimal hS b.compact.isClosed)
  have hu := frontier_subset_closure.trans (closure_minimal hU b.compact.isClosed)
  rw [h.image ht hp hs,h.image ht hp hu,h.image ht hp (inter_subset_left.trans hs)]
  exact (Set.image_inter (Homeomorph.smulOfNeZero (α := Vec) _ hp.ne').injective).symm
end Solution

end Motion
end Kasumi.FreeBoundary
end
#print axioms Kasumi.FreeBoundary.positive_before
#print axioms Kasumi.FreeBoundary.Motion.Solution.shorten
#print axioms Kasumi.FreeBoundary.Motion.Solution.particle
#print axioms Kasumi.FreeBoundary.Motion.Solution.gradient
#print axioms Kasumi.FreeBoundary.Motion.Solution.interior_gradient
#print axioms Kasumi.FreeBoundary.Motion.Solution.image
#print axioms Kasumi.FreeBoundary.Motion.Solution.injective
#print axioms Kasumi.FreeBoundary.Motion.Solution.shape
#print axioms Kasumi.FreeBoundary.Motion.Solution.interface
