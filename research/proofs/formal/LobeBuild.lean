import OpticSummary

/-! An exact, quadratic-size computation for the compensation coefficients. Two adjacent rows are sufficient. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic.Lobe
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
open Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {σ η : ℚ} {o : Ordering}
open Polynomial.Chebyshev
variable {p q : ℝ[X]}
variable {U V : List ℝ} {F G : ℝ → ℝ} {H A E : ℕ → ℝ}
variable (D₀ : ℝ) (g₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {T₀ : Train a} {t₀ : ℝ} {J : List ℝ} {u : History a n}
open Kasumi.BuriedFV

def steer (A B : ℕ → ℚ) (j : ℕ) : ℚ :=
  4*(if j=0 then 0 else B (j-1))-2*B j-A j

def extend (n : ℕ) (A : Held (ℕ → ℚ)) (j : ℕ) := if j≤n then A.get j else 0

def make : ℕ → Held (ℕ → ℚ) × Held (ℕ → ℚ)
  | 0 => (memo 1 (fun i => if i=0 then 1 else 0),
           memo 2 (fun i => if i=0 then -1 else if i=1 then 2 else 0))
  | n+1 =>
    let w := make n
    (w.2,memo (n+3) (steer (extend n w.1) (extend (n+1) w.2)))

def terms (n : ℕ) : Held (ℕ → ℚ) :=
  let A := (make n).1
  memo (n+2) (fun j => if j=0 then 0 else (lip n:ℚ)*A.get (j-1)/j)

def represents (A : Held (ℕ → ℚ)) (n : ℕ) := ∀ j, (A.get j:ℝ)=(wave n).coeff j

theorem extended {A : Held (ℕ → ℚ)} (h : represents A n) (j : ℕ) :
    (extend n A j:ℝ)=(wave n).coeff j := by
  rw [extend]
  split
  · exact h j
  rw [Rat.cast_zero,coeff_eq_zero_of_natDegree_lt ((width n).trans_lt (by omega))]

theorem doubled (n : ℕ) : represents (make n).1 n ∧ represents (make n).2 (n+1) := by
  induction n with
  | zero =>
    constructor
    · intro j
      simp only [make,memo_eq,wave,Polynomial.coeff_one]
      split <;> simp
    intro j
    simp only [make,memo_eq,wave,coeff_sub,coeff_C_mul,coeff_X,coeff_C]
    split_ifs <;> first | omega | norm_num
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    intro j
    simp only [make,memo_eq,steer,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,wave,
      coeff_sub,coeff_C_mul]
    rw [extended ih.1 j,extended ih.2 j]
    cases j with
    | zero => simp
    | succ j => simp [coeff_X_mul];exact extended ih.2 j

theorem written (n j : ℕ) : ((terms n).get j:ℝ)=(decode n).coeff j := by
  simp only [terms,memo_eq]
  cases j with
  | zero =>
    simp [decode,primitive,finset_sum_coeff,coeff_C_mul_X_pow]
  | succ j =>
    rw [if_neg (by omega),Nat.add_sub_cancel,Rat.cast_div,Rat.cast_mul,show ((lip n:ℚ):ℝ)=(lip n:ℝ) by simp [lip],
      (doubled n).1 j,decode,coefficients,profile,coeff_C_mul,Nat.cast_add,Nat.cast_one]
    split
    · push_cast;rfl
    rw [coeff_eq_zero_of_natDegree_lt ((width n).trans_lt (by omega)),mul_zero,zero_div]

end Kasumi.Buried.Moment.Higher.Optic.Lobe
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.extended
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.doubled
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.written
