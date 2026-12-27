import SimplexTraceMoment
import SimplexWeights
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual reference integrals on the last coordinate face. The other
local faces are covered by the vertex permutation. Positivity and
monotonicity apply to continuous functions, including clipped fluxes. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open intervalIntegral

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ}

def lineCut (p : Scalar Plane) (x : Pt Unit) := p ![x (),0]
def triangleCut (p : Scalar Space) (x : Pt Plane) := p ![x 0,x 1,0]
def edgeIntegral (p : Scalar Plane) := ∫ t in (0:ℝ)..1, p ![t,0]
def triangleIntegral (p : Scalar Space) := integral2 (triangleCut p)

omit [DecidableEq I] [DecidableEq B] in
theorem poly_affine_comp {p : Scalar I} (hp : Poly n p) (f : Pt B → Pt I)
    (hf : ∀ i, Poly 1 (fun x => f x i)) : Poly n (p ∘ f) := by
  induction hp with
  | term a ha =>
    exact poly_mono (poly_prod univ (p := fun i x => f x i ^ a i)
      (k := a) (fun i _ => poly_power (hf i) (a i))) ha
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | scale c _ ih => exact ih.scale c

theorem edge_exact {p : Scalar Plane} (hp : Poly 7 p) :
    normalizedFace planeRule4 (some 1) p = fact 4 * edgeIntegral p := by
  have h : Poly 7 (lineCut p) := by
    apply poly_affine_comp hp (fun x : Pt Unit => ![x (),0])
    intro i; fin_cases i
    · exact poly_coord ()
    · exact poly_const _ _
  have he : planeRule4.Q (some 1) p = edgeIntegral p := by
    change (∑ i, uniform4.w i * along (lineCut p) (uniform4.t i)) = _
    rw [segment_real uniform4 one_pos h]
    simp [edgeIntegral,density1,along,lineCut]
  rw [normalizedFace,LinearMap.smul_apply,smul_eq_mul,he]
  change fact 4 / fact 1 * _ = _
  rw [show fact 1 = 1 by norm_num [fact],div_one]

theorem triangle_exact {p : Scalar Space} (hp : Poly 9 p) :
    normalizedFace spaceRule5 (some 2) p = fact 6 * triangleIntegral p := by
  have h : Poly 9 (triangleCut p) := by
    apply poly_affine_comp hp (fun x : Pt Plane => ![x 0,x 1,0])
    intro i; fin_cases i
    · exact poly_coord 0
    · exact poly_coord 1
    · exact poly_const _ _
  have he : spaceRule5.Q (some 2) p = fact 2 * triangleIntegral p := by
    change (areaVolume collapsed5 uniform5).Q (triangleCut p) = _
    rw [volume_exact _ h,avg_real2 h,triangleIntegral]
  rw [normalizedFace,LinearMap.smul_apply,smul_eq_mul,he]
  change fact 6 / fact 2 * _ = _
  field_simp [fact_nonzero]
  ring

theorem line_continuous {p : Scalar Plane} (hp : Continuous p) :
    Continuous (fun t : ℝ => p ![t,0]) := by
  apply hp.comp (f := fun t => ![t,0])
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> simp [continuous_const,continuous_id']

theorem triangle_continuous {p : Scalar Space} (hp : Continuous p) :
    Continuous (fun t : ℝ × ℝ => p ![t.1,t.2,0]) := by
  apply hp.comp (f := fun t : ℝ × ℝ => ![t.1,t.2,0])
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> simp [continuous_const,continuous_fst,continuous_snd]

theorem row_continuous {p : Scalar Space} (hp : Continuous p) :
    Continuous (ySlice (triangleCut p)) :=
  continuous_parametric_intervalIntegral_of_continuous
    (f := fun x y => p ![x,y,0]) (triangle_continuous hp) (continuous_const.sub continuous_id)

theorem edge_mono {p q : Scalar Plane} (hp : Continuous p) (hq : Continuous q)
    (h : ∀ x, Inside x → OnFace (some 1) x → p x ≤ q x) : edgeIntegral p ≤ edgeIntegral q :=
  integral_mono_on zero_le_one ((line_continuous hp).intervalIntegrable _ _)
    ((line_continuous hq).intervalIntegrable _ _)
    (fun t ht => h (linePoint (some 1) t) (line_inside _ ht) (line_on _ _))

theorem triangle_mono {p q : Scalar Space} (hp : Continuous p) (hq : Continuous q)
    (h : ∀ x, Inside x → OnFace (some 2) x → p x ≤ q x) :
    triangleIntegral p ≤ triangleIntegral q := by
  apply integral_mono_on zero_le_one ((row_continuous hp).intervalIntegrable _ _)
    ((row_continuous hq).intervalIntegrable _ _)
  intro x hx
  have he {a : Scalar Space} (ha : Continuous a) : Continuous (fun y : ℝ => a ![x,y,0]) :=
    (triangle_continuous ha).comp (continuous_const.prodMk continuous_id)
  apply integral_mono_on (sub_nonneg.mpr hx.2) ((he hp).intervalIntegrable _ _)
    ((he hq).intervalIntegrable _ _)
  intro y hy
  refine h ![x,y,0] ⟨?_,?_⟩ rfl
  · intro i
    fin_cases i
    · exact hx.1
    · exact hy.1
    · exact le_rfl
  · simp [slack,Fin.sum_univ_three]; linarith [hy.2]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.poly_affine_comp
#print axioms Kasumi.Simplex.edge_exact
#print axioms Kasumi.Simplex.triangle_exact
#print axioms Kasumi.Simplex.line_continuous
#print axioms Kasumi.Simplex.triangle_continuous
#print axioms Kasumi.Simplex.row_continuous
#print axioms Kasumi.Simplex.edge_mono
#print axioms Kasumi.Simplex.triangle_mono
