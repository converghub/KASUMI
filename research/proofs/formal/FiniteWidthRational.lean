import FiniteWidthSharp

/-! An exact triangular solve for the discrete primitive. Factorials and the right hand side are tabulated to avoid recursive binomial expansion. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic PressureScan
variable {δ : ℚ}

/-- A bounded rational row, with zero outside the tabulated indices. -/
def storeRow (m : ℕ) (f : ℕ → ℚ) : Held (ℕ → ℚ) :=
  let a := cache (fun i : Fin (m+1) => f i)
  ⟨fun j => if h : j<m+1 then a.get ⟨j,h⟩ else 0,m+1⟩

def factorials (m : ℕ) := memo (m+1) (fun i => (i.factorial:ℚ))

def binom (m i j : ℕ) : ℚ :=
  let a := (factorials m).get
  a j/(a i*a (j-i))

theorem stored (f : ℕ → ℚ) (m j : ℕ) :
    (storeRow m f).get j=if j<m+1 then f j else 0 := by
  simp only [storeRow,cache_eq]
  split <;> rfl

theorem binomial (m : ℕ) (hi : i≤j) : (binom m i j:ℝ)=(j.choose i:ℝ) := by
  simp only [binom,factorials,memo_eq,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast]
  have h₁ : (i.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero i
  have h₂ : ((j-i).factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (j-i)
  rw [div_eq_iff (mul_ne_zero h₁ h₂),←mul_assoc]
  exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi).symm

def rhs (n : ℕ) (r : ℚ) : Held (ℕ → ℚ) :=
  let a := (Lobe.make n).1
  memo (n+1) (fun i => (-1:ℚ)^n*a.get i*r^i)

theorem rhs_exact (n : ℕ) (r : ℚ) (i : ℕ) :
    ((rhs n r).get i:ℝ)=(target n (r:ℝ)).coeff i := by
  simp only [rhs,memo_eq,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,
    (Lobe.doubled n).1 i,target,zoom_coeff,mirror,coeff_C_mul,sign]

def row (m : ℕ) (S a A : ℕ → ℚ) (i : ℕ) : ℚ :=
  (S i - ∑ j∈Finset.range (m-(i+1)), A (i+2+j)*(a (i+2+j)/(a i*a (2+j))))/(i+1:ℚ)

theorem row_exact (hw : p.natDegree≤m) (hi : i<m) (S A : ℕ → ℚ)
    (hs : (S i:ℝ)=(jump p).coeff i) (ha : ∀ j, i+1<j → (A j:ℝ)=p.coeff j) :
    (row m S (factorials m).get A i:ℝ)=p.coeff (i+1) := by
  have hu (j : ℕ) :
      ((factorials m).get (i+2+j) / ((factorials m).get i*(factorials m).get (2+j)):ℚ)=
        binom m i (i+2+j) := by
    rw [binom,show i+2+j-i=2+j by omega]
  simp only [row,hu,Rat.cast_div,Rat.cast_sub,Rat.cast_sum,Rat.cast_mul,Rat.cast_add,
    Rat.cast_one,Rat.cast_natCast,hs,jump_row hw hi]
  have hh (j : ℕ) : (A (i+2+j):ℝ)=p.coeff (i+2+j) := ha _ (by omega)
  have hg (j : ℕ) : (binom m i (i+2+j):ℝ)=((i+2+j).choose i:ℝ) :=
    binomial m (by omega)
  simp only [hh,hg,add_sub_cancel_right]
  exact mul_div_cancel_right₀ _ (by positivity)

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.stored
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.binomial
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.rhs_exact
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.row_exact
