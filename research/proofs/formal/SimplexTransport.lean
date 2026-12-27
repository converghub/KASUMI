import SimplexChain

/-! The curved transport field in reference coordinates. It is the
predicted physical velocity plus J/Z times both reference corrections.
The proof of the differential identity only needs Z nonzero at the point.
The face transfer requires it on the reference facets. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {F u U : Field I} {A : Tensor I} {Z : Scalar I} {x : Pt I} {n k : ℕ}

def delta (δ : Side I → ℝ) (c : Index I n → ℝ) (i : I) (x : Pt I) :=
  rt δ i x + bubble (expansion c) i x

def transport (F : Field I) (Z : Scalar I) (u : Field I) (δ : Side I → ℝ)
    (c : Index I n → ℝ) (a : I) (x : Pt I) :=
  u a x + push F Z (delta δ c) a x

def faceRate (R : Rule I k) (A : Tensor I) (u : Field I) := rate R (applyMatrix A u)

theorem poly_delta (δ : Side I → ℝ) (c : Index I n → ℝ) (i : I) : Poly (n+1) (delta δ c i) :=
  (poly_mono (poly_rt δ i) (Nat.succ_le_succ (Nat.zero_le n))).add
    (poly_bubble (poly_expansion c) i)

theorem push_distributes (F : Field I) (Z : Scalar I) (δ : Side I → ℝ)
    (c : Index I n → ℝ) (i : I) (x : Pt I) :
    push F Z (delta δ c) i x =
      push F Z (rt δ) i x + push F Z (bubble (expansion c)) i x := by
  simp only [push,applyMatrix,delta,mul_add,sum_add_distrib,add_div]

theorem smooth_transport (g : Geometry F A Z) (hz : Z x ≠ 0) (hu : ∀ a, Poly 2 (u a))
    (δ : Side I → ℝ) (c : Index I n → ℝ) : SmoothAt (transport F Z u δ c) x := by
  intro i j
  have h := (regular (hu j) i x).plus (smooth_push g hz (poly_delta δ c) i j)
  unfold transport
  rw [h.der]
  exact h

theorem transport_pull (g : Geometry F A Z) (hz : Z x ≠ 0) (u : Field I)
    (δ : Side I → ℝ) (c : Index I n → ℝ) (i : I) :
    applyMatrix A (transport F Z u δ c) i x = updated (applyMatrix A u) δ c i x := by
  have h : applyMatrix A (transport F Z u δ c) i x =
      applyMatrix A u i x + applyMatrix A (push F Z (delta δ c)) i x := by
    simp only [applyMatrix,transport,mul_add,sum_add_distrib]
  rw [h,pull_push g hz,updated,delta,add_assoc]

theorem transport_derivative (g : Geometry F A Z) (hz : Z x ≠ 0) (u : Field I)
    (δ : Side I → ℝ) (c : Index I n → ℝ) (i : I) :
    D i (applyMatrix A (transport F Z u δ c) i) x =
      D i (updated (applyMatrix A u) δ c i) x := by
  have h := HasDerivAt.continuousAt (regular g.determinant i x)
  have he := h.eventually_ne (y := 0) (by rw [axis_zero]; exact hz)
  unfold D
  apply Filter.EventuallyEq.deriv_eq
  exact he.mono fun _ ht => transport_pull g ht u δ c i

theorem transport_piola (g : Geometry F A Z) (hz : Z x ≠ 0) (hu : ∀ a, Poly 2 (u a))
    (δ : Side I → ℝ) (c : Index I n → ℝ) :
    weighted A (transport F Z u δ c) x = divergence (updated (applyMatrix A u) δ c) x := by
  rw [← piola g (smooth_transport g hz hu _ _)]
  exact sum_congr rfl (fun i _ => transport_derivative g hz u δ c i)

theorem transport_trace (g : Geometry F A Z) (hz : Z x ≠ 0) (u : Field I)
    (δ : Side I → ℝ) (c : Index I n → ℝ) {f : Side I} (hf : OnFace f x) :
    normal (applyMatrix A (transport F Z u δ c)) f x =
      normal (applyMatrix A u) f x + fact (Fintype.card I - 1) * δ f := by
  rw [← normal_updated (applyMatrix A u) δ c hf]
  cases f <;> simp only [normal,transport_pull g hz]

theorem transport_rate (g : Geometry F A Z) (hz : ∀ y, Inside y → Z y ≠ 0) (u : Field I)
    (R : Rule I k) (δ : Side I → ℝ) (c : Index I n → ℝ) (f : Side I) :
    faceRate R A (transport F Z u δ c) f = faceRate R A u f + δ f := by
  unfold faceRate
  rw [← rate_updated R (applyMatrix A u) δ c f]
  unfold rate
  congr 1
  apply rule_local
  exact fun y hy hf => (transport_trace g (hz y hy) u δ c hf).trans
    (normal_updated (applyMatrix A u) δ c hf).symm

end Kasumi.Simplex

#print axioms Kasumi.Simplex.poly_delta
#print axioms Kasumi.Simplex.push_distributes
#print axioms Kasumi.Simplex.smooth_transport
#print axioms Kasumi.Simplex.transport_pull
#print axioms Kasumi.Simplex.transport_derivative
#print axioms Kasumi.Simplex.transport_piola
#print axioms Kasumi.Simplex.transport_trace
#print axioms Kasumi.Simplex.transport_rate
