import sweep_line
import reaction_riesz
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The kinetic norm controls the evaluations of displacement and its
spatial derivatives. The space is allowed to be infinite dimensional. -/
structure Kernel (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  e : Axis → Vec → H
  smooth : ∀ i, ContDiff ℝ 2 (e i)

variable (L : Kernel H)

def displ (q : H) (x : Vec) : Vec := fun i => ⟪L.e i x,q⟫
def place (q : H) (x : Vec) : Vec := x + displ L q x
def basis (x : Vec) (i j : Axis) : H := fderiv ℝ (L.e i) x (Pi.single j 1)
def grad (q : H) (x : Vec) : Mat := fun i j => ⟪basis L x i j,q⟫
def matrix (q : H) (x : Vec) := eye + grad L q x
def vol (q : H) (x : Vec) := jac (matrix L q x)
def Good (K : Set Vec) : Set H := {q | ∀ x ∈ K, 0 < vol L q x}

theorem grad_displ (q : H) (x : Vec) : spatial (displ L q) x = grad L q x := by
  have h (i : Axis) := (L.smooth i).differentiable (by norm_num) x
  have hd := fderiv_pi (φ := fun i t => ⟪L.e i t,q⟫)
    (fun i => (h i).inner ℝ (differentiableAt_const _))
  funext i j
  unfold spatial displ
  rw [hd]
  change (fderiv ℝ (fun t => ⟪L.e i t,q⟫) x) _ = _
  rw [fderiv_inner_apply ℝ (h i) (differentiableAt_const _)]
  simp [grad,basis]

theorem spatial_place (q : H) (x : Vec) : spatial (place L q) x = matrix L q x := by
  have hd : DifferentiableAt ℝ (displ L q) x := differentiableAt_pi.mpr fun i =>
    ((L.smooth i).differentiable (by norm_num) x).inner ℝ (differentiableAt_const _)
  rw [matrix,← spatial_id x,← grad_displ]
  funext i j
  unfold spatial place
  rw [fderiv_add (differentiableAt_id' (𝕜:=ℝ)) hd]
  rfl

theorem smooth_basis (i j : Axis) : ContDiff ℝ 1 (fun x => basis L x i j) :=
  ((L.smooth i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem smooth_matrix (i j : Axis) :
    ContDiff ℝ 1 (fun z : H × Vec => matrix L z.1 z.2 i j) :=
  contDiff_const.add (ContDiff.inner ℝ ((smooth_basis L i j).comp contDiff_snd) contDiff_fst)

theorem smooth_vol : ContDiff ℝ 1 (Function.uncurry (vol L)) := by
  have hf := smooth_matrix L
  change ContDiff ℝ 1 (fun z : H × Vec => jac (matrix L z.1 z.2))
  simp only [jac,Matrix.det_fin_three,Matrix.of_apply]
  repeat' first | exact hf _ _ | apply ContDiff.sub | apply ContDiff.add | apply ContDiff.mul

theorem all_open {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {F : A → B → ℝ} (hf : Continuous (Function.uncurry F))
    {K : Set B} (hc : IsCompact K) : IsOpen {q | ∀ x ∈ K, 0 < F q x} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro q hq
  have ho : IsOpen {p : A × B | 0 < F p.1 p.2} :=
    isOpen_lt (continuous_const (y := (0:ℝ))) hf
  have hs : ({q} : Set A) ×ˢ K ⊆ {p : A × B | 0 < F p.1 p.2} := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩
    change a = q at ha
    subst a
    exact hq x hx
  obtain ⟨u,w,hu,_,hm,hw,he⟩ := generalized_tube_lemma isCompact_singleton hc ho hs
  refine ⟨u,?_,hu,hm (mem_singleton q)⟩
  intro a ha x hx
  exact he (show (a,x) ∈ u ×ˢ w from ⟨ha,hw hx⟩)

theorem open_good {K : Set Vec} (hc : IsCompact K) : IsOpen (Good L K) :=
  all_open (smooth_vol L).continuous hc

theorem rest_good (K : Set Vec) : (0:H) ∈ Good L K := by
  intro x _
  have he : matrix L 0 x = eye := by ext; simp [matrix,grad]
  simp +decide [vol,he,jac,Matrix.det_fin_three,eye]

theorem grad_rate {q : ℝ → H} {t : ℝ} {v : H} (hq : HasDerivAt q v t)
    (x : Vec) (i j : Axis) :
    HasDerivAt (fun s => matrix L (q s) x i j) (grad L v x i j) t := by
  simpa [matrix,grad] using
    ((HasDerivAt.inner ℝ (hasDerivAt_const t (basis L x i j)) hq).const_add (eye i j))

theorem place_rate {q : ℝ → H} {t : ℝ} {v : H} (hq : HasDerivAt q v t)
    (x : Vec) : HasDerivAt (fun s => place L (q s) x) (displ L v x) t := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa [place,displ] using
    ((HasDerivAt.inner ℝ (hasDerivAt_const t (L.e i x)) hq).const_add (x i))

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.grad_displ
#print axioms Kasumi.FreeBoundary.Medium.spatial_place
#print axioms Kasumi.FreeBoundary.Medium.smooth_basis
#print axioms Kasumi.FreeBoundary.Medium.smooth_matrix
#print axioms Kasumi.FreeBoundary.Medium.smooth_vol
#print axioms Kasumi.FreeBoundary.Medium.all_open
#print axioms Kasumi.FreeBoundary.Medium.open_good
#print axioms Kasumi.FreeBoundary.Medium.rest_good
#print axioms Kasumi.FreeBoundary.Medium.grad_rate
#print axioms Kasumi.FreeBoundary.Medium.place_rate
