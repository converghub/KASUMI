import ImpactQuadraticStart

/-! Eliminate the hidden energy. One pair compares one lower and one upper row.
The objective is the conditional energy width, possibly negative. A separation
oracle needs two independent minima and the two coordinate tests. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

abbrev Cut (ι : Type*) := (ι × ι) ⊕ Bool

def pairRow (x y : Row) : Row := ⟨x.e+y.e,-1,x.a+y.a,x.b+y.b,x.k+y.k⟩

def width (t τ σ p q : ℝ) (A : ι → Reading) : Cut ι → Row :=
  Sum.elim (fun ij => pairRow (Quadratic.lower t τ σ (A ij.1)) (Quadratic.upper t τ σ (A ij.2))) (threshold p q)

def low (t τ σ : ℝ) (A : ι → Reading) (r : Quote) (i : ι) :=
  eval (Quadratic.lower t τ σ (A i)) 0 r

def high (t τ σ : ℝ) (A : ι → Reading) (r : Quote) (i : ι) :=
  eval (Quadratic.upper t τ σ (A i)) 0 r

theorem pair_eval (i j : ι) :
    eval (width t τ σ p q A (.inl (i,j))) v r =
      low t τ σ A r i + high t τ σ A r j - v := by
  simp only [eval,width,Sum.elim_inl,pairRow,low,high]
  ring

theorem threshold_eval :
    eval (width t τ σ p q A (.inr false)) v r = r.1-p ∧
    eval (width t τ σ p q A (.inr true)) v r = r.2-q :=
  threshold_rows

theorem lower_slack (i : ι) :
    eval (sensor t τ σ p q A (.inl (i,false))) u r = low t τ σ A r i + u := by
  simp only [eval,sensor,Sum.elim_inl,Bool.false_eq_true,if_false,low,Quadratic.lower]
  ring

theorem upper_slack (j : ι) :
    eval (sensor t τ σ p q A (.inl (j,true))) u r = high t τ σ A r j - u := by
  simp only [eval,sensor,Sum.elim_inl,if_true,high,Quadratic.upper]
  ring

theorem curvature_eq (i : Cut ι) :
    (2*t) * |(width t τ σ p q A i).d| = (width t τ σ p q A i).k := by
  rcases i with ⟨i,j⟩|(_|_) <;> simp [width,pairRow,threshold,Quadratic.lower,Quadratic.upper,two_mul]

theorem curvature (t τ σ p q : ℝ) (A : ι → Reading) :
    Curvature (2*t) (width t τ σ p q A) :=
  fun i => (curvature_eq i).le

theorem upper_only (i : Cut ι) : ¬ IsLower (width t τ σ p q A i) := by
  rcases i with ⟨i,j⟩|(_|_) <;> simp [IsLower,width,pairRow,threshold]

theorem minimum [Finite ι] [Nonempty ι] (f : ι → ℝ) : ∃ i, ∀ j, f i ≤ f j := by
  letI := Fintype.ofFinite ι
  obtain ⟨i,_,h⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨i,fun j => h j (Finset.mem_univ j)⟩

structure Minima (t τ σ : ℝ) (A : ι → Reading) (r : Quote) (i j : ι) : Prop where
  left : ∀ k, low t τ σ A r i ≤ low t τ σ A r k
  right : ∀ k, high t τ σ A r j ≤ high t τ σ A r k

theorem minima [Finite ι] [Nonempty ι] (t τ σ : ℝ) (A : ι → Reading) (r : Quote) :
    ∃ i j, Minima t τ σ A r i j := by
  obtain ⟨i,hi⟩ := minimum (low t τ σ A r)
  obtain ⟨j,hj⟩ := minimum (high t τ σ A r)
  exact ⟨i,j,hi,hj⟩

variable {i j : ι}

theorem worst_pair (h : Minima t τ σ A r i j) (k l : ι) :
    eval (width t τ σ p q A (.inl (i,j))) v r ≤ eval (width t τ σ p q A (.inl (k,l))) v r := by
  rw [pair_eval,pair_eval]
  exact sub_le_sub (add_le_add (h.left k) (h.right l)) le_rfl

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.pair_eval
#print axioms Kasumi.Impact.Envelope.Blocking.threshold_eval
#print axioms Kasumi.Impact.Envelope.Blocking.lower_slack
#print axioms Kasumi.Impact.Envelope.Blocking.upper_slack
#print axioms Kasumi.Impact.Envelope.Blocking.curvature_eq
#print axioms Kasumi.Impact.Envelope.Blocking.curvature
#print axioms Kasumi.Impact.Envelope.Blocking.upper_only
#print axioms Kasumi.Impact.Envelope.Blocking.minimum
#print axioms Kasumi.Impact.Envelope.Blocking.minima
#print axioms Kasumi.Impact.Envelope.Blocking.worst_pair
