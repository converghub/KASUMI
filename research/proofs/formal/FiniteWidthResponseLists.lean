import FiniteWidthResponseScalar

/-! Any scalar response gives an additive estimator. The class of competitors may use the entire raw vector nonlinearly. The lower sums enter through a fixed linear correction. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {U V : List ℝ} {E H : ℕ → ℝ} {F : ℝ → ℝ} {R : List ℝ → ℝ}

def feedback (n : ℕ) (p : ℝ[X]) (R : List ℝ → ℝ) (H : ℕ → ℝ) (V : List ℝ) :=
  R V-Lobe.lowerSum n p H

def Responds (n m : ℕ) (d : ℝ) (E : ℕ → ℝ) (p : ℝ[X]) (R : List ℝ → ℝ) (A : ℝ) :=
  ∀ (U V : List ℝ) (H : ℕ → ℝ), U.length=m → Lobe.measured d U V →
    (∀ i≤n, |powers U i-H i|≤E i) → |powers U (n+1)-feedback n p R H V|≤A

def totals (F : ℝ → ℝ) (V : List ℝ) := testSum V F

theorem additive_response (hp : Lobe.admissible n p) (h : Responsive d p F B)
    (hd : Lobe.measured d U V) (he : ∀ i≤n, |powers U i-H i|≤E i) :
    |powers U (n+1)-feedback n p (totals F) H V|≤U.length*B+Lobe.surcharge n p E := by
  rw [←Lobe.recovers hp U,Lobe.combine,feedback,totals,sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add (Lobe.transmit hd h) (Lobe.spent _ he))

theorem response_total (hp : Lobe.admissible n p) (h : Responsive d p F B)
    (m : ℕ) (E : ℕ → ℝ) :
    Responds n m d E p (totals F) (m*B+Lobe.surcharge n p E) := by
  intro U V H hu hd he
  rw [←hu]
  exact additive_response hp h hd he

theorem shift_reverse (he : ∀ i≤n, 0≤E i) (p : ℝ[X]) (H : ℕ → ℝ) :
    ∀ i≤n, |H i-shifted p (-E) H i|≤E i := by
  intro i hi
  rw [shifted]
  split <;> simp [abs_of_nonneg (he i hi)]

theorem surcharge_neg (p : ℝ[X]) (n : ℕ) (E : ℕ → ℝ) :
    Lobe.surcharge n p (-E)= -Lobe.surcharge n p E := by
  simp [Lobe.surcharge,Finset.sum_neg_distrib]

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.additive_response
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.response_total
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.shift_reverse
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.surcharge_neg
