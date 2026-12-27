import SparseIndependence

/-! Every nontrivial sparse multiplier equation has at most as many positive roots as there are participating sensor powers. -/
noncomputable section
namespace Kasumi.Buried.Moment.Sparse
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {F G H J : ℝ → ℝ} {U : Finset ℝ} {R₀ R₁ : Finset ℕ} {c b₀ : ℕ → ℝ}

variable {I : Finset ℕ} {v : ℝ}

def freq (o : ℝ) (i : ℕ) (r : Coords N) :=
  weighted signs (fun p => (p-o)^(i+1)) r

def slope (o : ℝ) (i : ℕ) (p : ℝ) := ((i:ℝ)+1)*(p-o)^i

def powersAt (o : ℝ) (S : Train a) (k : ℕ) :=
  testSum S.points (fun p => (p-o)^k)

def contrast (o : ℝ) (k : ℕ) (S T : Train a) := powersAt o S k-powersAt o T k

variable {o : ℝ}
def extend (w : ↥I → ℝ) (j : ℕ) := if h : j∈I then w ⟨j,h⟩*((j:ℝ)+1) else 0

theorem unravel (w : ↥I → ℝ) (v x : ℝ) :
    mix o I (extend w) 0 (pole 1) (-v) x=
      (∑ i : ↥I, w i * slope o i.val x)+v*derivativeInv x := by
  rw [mix,←Finset.sum_coe_sort]
  simp only [Nat.sub_zero,slope,extend,dif_pos (Subtype.property _),
    mul_assoc,derivativeInv,pole,one_div,inv_pow,mul_neg,neg_mul]

theorem sparse_bound (ho : o≤a.lo) (w : ↥I → ℝ) (hn : (w,v)≠0)
    (hh : ∀ x∈U, x∈Ioo a.lo a.hi ∧
      (∑ i : ↥I, w i * slope o i.val x)+v*derivativeInv x=0) :
    U.card≤I.card := by
  by_contra! hc
  obtain ⟨hv,hw⟩ := independent (c:=extend w) (v:=-v) ho (pole_sign a _ 1)
    (fun i _ => Nat.zero_le i) hc (fun p hp => ⟨(hh _ hp).1,by rw [unravel,(hh _ hp).2]⟩)
  refine hn (Prod.ext ?_ (neg_eq_zero.mp hv))
  funext i
  have h := hw i i.property
  rw [extend,dif_pos i.property] at h
  exact (mul_eq_zero.mp h).resolve_right (by positivity)

end Kasumi.Buried.Moment.Sparse
#print axioms Kasumi.Buried.Moment.Sparse.unravel
#print axioms Kasumi.Buried.Moment.Sparse.sparse_bound
