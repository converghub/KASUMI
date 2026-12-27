import SimplexForceMoment

/-! Bilinearity of the two reference factors. This applies both to the
signed monomials of one P2 shape function and to nodal combinations. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n m : ℕ} {α β : Type} [Fintype α] [Fintype β]

def combine (φ : α → Scalar I) (v : α → ℝ) (x : Pt I) := ∑ i, v i * φ i x

omit [DecidableEq I] in
theorem poly_combine {φ : α → Scalar I} (hφ : ∀ i, Poly n (φ i)) (v : α → ℝ) :
    Poly n (combine φ v) :=
  poly_sum _ (p := fun i x => v i * φ i x) (fun i _ => (hφ i).scale _)

theorem combine_derivative {φ : α → Scalar I} (hφ : ∀ i, Poly n (φ i))
    (v : α → ℝ) (j : I) (x : Pt I) :
    D j (combine φ v) x = ∑ i, v i * D j (φ i) x := by
  unfold combine
  rw [D_sum _ (p := fun i x => v i * φ i x) (fun i _ => (hφ i).scale _)]
  exact sum_congr rfl fun i _ => congrFun (D_scale (hφ i) (v i) j) x

theorem advect_combination (u : Field I) {φ : α → Scalar I} (hφ : ∀ i, Poly n (φ i))
    (v : α → ℝ) (x : Pt I) :
    advect u (combine φ v) x = ∑ i, v i * advect u (φ i) x := by
  simp only [advect,combine_derivative hφ,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

omit [DecidableEq I] in
theorem integrate_combine (V : Volume I m) (φ : α → Scalar I) (v : α → ℝ) :
    integrate V (combine φ v) = ∑ i, v i * integrate V (φ i) := by
  unfold combine
  rw [integrate_sum _ (fun i x => v i * φ i x)]
  exact sum_congr rfl fun i _ => integrate_scale _ _ _

theorem ray_combination (V : Volume I m) (f : Side I) (φ : α → Scalar I)
    {ψ : β → Scalar I} (hψ : ∀ j, Poly n (ψ j)) (v : α → ℝ) (u : β → ℝ) :
    rayIntegral V f (combine φ v) (combine ψ u) =
      ∑ i, v i * ∑ j, u j * rayIntegral V f (φ i) (ψ j) := by
  let pair (i : α) (j : β) (x : Pt I) := φ i x * advect (ray f) (ψ j) x
  have he : (fun x => combine φ v x * advect (ray f) (combine ψ u) x) =
      combine (fun i => combine (pair i) u) v := by
    funext x
    rw [advect_combination _ hψ]
    simp only [combine,pair,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  unfold rayIntegral
  rw [he,integrate_combine]
  exact sum_congr rfl fun i _ => congrArg (v i * ·) (integrate_combine _ _ _)

theorem rt_integral (V : Volume I m) (δ : Side I → ℝ) (p q : Scalar I) :
    integrate V (fun x => p x * advect (rt δ) q x) =
      fact (Fintype.card I - 1) * ∑ f, δ f * rayIntegral V f p q := by
  let integrand (f : Side I) (x : Pt I) := p x * advect (ray f) q x
  have he : (fun x => p x * advect (rt δ) q x) =
      (fun x => fact (Fintype.card I-1) * combine integrand δ x) := by
    funext x
    rw [rt_direction]
    simp only [combine,integrand,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [he,integrate_scale,integrate_combine]
  rfl

end Kasumi.Simplex

#print axioms Kasumi.Simplex.poly_combine
#print axioms Kasumi.Simplex.combine_derivative
#print axioms Kasumi.Simplex.advect_combination
#print axioms Kasumi.Simplex.integrate_combine
#print axioms Kasumi.Simplex.ray_combination
#print axioms Kasumi.Simplex.rt_integral
