import ImpactQuadraticExtension

/-! Cross products of active slack gradients encode exactly the original table gaps. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {A : ι → Reading} {f : Plane → ℝ} {τ σ L H : ℝ}


def cross (z y : Row) (r : Quote) := gx z r*gx y r + gy z r*gy y r
def separation (t : ℝ) (x y : Reading) :=
  y.U - (supportPlane x y.τ y.s + penalty t y.P y.T x.P x.T)

theorem cross_symm (x y : Row) : cross x y r = cross y x r := by
  unfold cross
  ring

theorem cross_identity (x y : Reading) :
    cross (lower t τ σ x) (upper t τ σ y) r =
      t*(separation t x y - eval (lower t τ σ x) u r - eval (upper t τ σ y) u r) := by
  simp only [cross,gx,gy,lower,upper,eval,separation,supportPlane,penalty,normSq]
  ring

theorem separation_nonneg (h : FitsTable t A) (i j : ι) :
    0 ≤ separation t (A i) (A j) := by
  by_cases hij : i = j
  · subst j
    simp [separation,supportPlane,penalty]
  exact sub_nonneg.mpr (h.2 i j hij).le

def IsLower (z : Row) := 0 < z.d

theorem cross_nonneg (ht : 0 < t) (h : FitsTable t A) (i j : Side ι)
    (hi : IsLower (rows t τ σ A i)) (hj : ¬ IsLower (rows t τ σ A j))
    (he : eval (rows t τ σ A i) u r = 0) (hf : eval (rows t τ σ A j) u r = 0) :
    0 ≤ cross (rows t τ σ A i) (rows t τ σ A j) r := by
  rcases i with ⟨i,_|_⟩|(_|_) <;>
    norm_num [IsLower,rows,lower,upper,axis] at hi
  rcases j with ⟨j,_|_⟩|(_|_)
  · simp [IsLower,rows,lower] at hj
  · change 0 ≤ cross (lower _ _ _ _) (upper _ _ _ _) _
    change eval (lower _ _ _ _) _ _ = _ at he
    change eval (upper _ _ _ _) _ _ = _ at hf
    rw [cross_identity (u := u),he,hf,sub_zero,sub_zero]
    exact mul_nonneg ht.le (separation_nonneg h i j)
  · have h0 := (axis_eval (u := u) (r := r)).1.symm.trans hf
    simp [rows,lower,axis,cross,gx,gy,h0]
    exact mul_nonneg ht.le (h.1 i).2.1.le
  · have h0 := (axis_eval (u := u) (r := r)).2.symm.trans hf
    simp [rows,lower,axis,cross,gx,gy,h0]
    exact mul_nonneg ht.le (h.1 i).2.2.le

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.cross_symm
#print axioms Kasumi.Impact.Envelope.Quadratic.cross_identity
#print axioms Kasumi.Impact.Envelope.Quadratic.separation_nonneg
#print axioms Kasumi.Impact.Envelope.Quadratic.cross_nonneg
