import ImpactSoftMax
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! Admissible gradients in a prescribed open convex set. Strict curvature
means positive second derivative in every nonconstant affine direction.
No compactness of the unit sphere is required. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Dual (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] ℝ

def line (x v : E) (t : ℝ) := x + t • v
def tangent (f : E → ℝ) (x y : E) := f x + fderiv ℝ f x (y-x)

structure GoodAt (K : Set (Dual E)) (f : E → ℝ) (p : E) : Prop where
  smooth : ContDiffAt ℝ (⊤ : ℕ∞) f p
  gradient : fderiv ℝ f p ∈ K
  positive : ∀ (x v : E) (t : ℝ), line x v t = p → v ≠ 0 →
    0 < deriv (deriv (fun s => f (line x v s))) t

def Good (K : Set (Dual E)) (f : E → ℝ) := ∀ p, GoodAt K f p
def Germ (K : Set (Dual E)) (f : E → ℝ) (p : E) := ∀ᶠ y in 𝓝 p, GoodAt K f y

variable {K : Set (Dual E)} {f g : E → ℝ} {p : E}

theorem line_deriv (x v : E) (t : ℝ) : HasDerivAt (line x v) v t := by
  simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add x)

theorem line_cont (x v : E) : Continuous (line x v) :=
  continuous_iff_continuousAt.mpr fun t => (line_deriv x v t).continuousAt

theorem line_zero (x v : E) : line x v 0 = x := by simp [line]

theorem differentiable (h : GoodAt K f p) : DifferentiableAt ℝ f p :=
  h.smooth.differentiableAt (by norm_num)

theorem variation (h : DifferentiableAt ℝ f p) (v : E) :
    HasDerivAt (fun t => f (line p v t)) (fderiv ℝ f p v) 0 :=
  h.hasFDerivAt.hasLineDerivAt v

theorem local_congr (h : GoodAt K f p) (he : g =ᶠ[𝓝 p] f) : GoodAt K g p := by
  refine ⟨h.smooth.congr_of_eventuallyEq he,by rw [he.fderiv_eq]; exact h.gradient,
    fun x v t ht hv => ?_⟩
  subst p
  have hh : (fun s => g (line x v s)) =ᶠ[𝓝 t] (fun s => f (line x v s)) :=
    he.comp_tendsto (line_cont x v).continuousAt
  rw [hh.deriv.deriv_eq]
  exact h.positive x v t rfl hv

theorem first_order (h : GoodAt K f p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 p, f y - tangent f p y ≤ ε * dist y p := by
  have hd := (differentiable h).hasFDerivAt
  have ht : Tendsto (fun y => y - p) (𝓝 p) (𝓝 0) := by
    simpa only [id_eq,sub_self] using ((continuousAt_id (x := p)).sub (continuousAt_const (y := p))).tendsto
  filter_upwards [ht.eventually ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).def hε)] with y hy
  simp only [add_sub_cancel,add_sub_cancel_left,Real.norm_eq_abs] at hy
  rw [tangent,dist_eq_norm_sub,←sub_sub]
  exact (le_abs_self _).trans hy

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.line_deriv
#print axioms Kasumi.Impact.Envelope.line_cont
#print axioms Kasumi.Impact.Envelope.line_zero
#print axioms Kasumi.Impact.Envelope.differentiable
#print axioms Kasumi.Impact.Envelope.variation
#print axioms Kasumi.Impact.Envelope.local_congr
#print axioms Kasumi.Impact.Envelope.first_order
