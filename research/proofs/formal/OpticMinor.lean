import OpticDeterminant

/-! Adjacent ordered minors retain their positive contribution and propagate one position per step. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}

theorem adjacent (h : Ordered N f g) (hi : i<N)
    (ha : 0≤x) (ha' : x≤1) (hb : 0≤y) :
    (4-(2-x)*(2-y))*det f g i (i+1) + x*(2-y)*det f g (i-1) i ≤
    inner f x (i-1) i (i+1)*inner g y (min (i+2) N) (i+1) i-
      inner g x (i-1) i (i+1)*inner f y (min (i+2) N) (i+1) i := by
  have he : 0≤2-x := by linarith
  let z := min (i+2) N
  have h₁ : i+1≤z := by unfold z;omega
  have h₂ : z≤N := min_le_right _ _
  have a := h (i-1) z (by omega) h₂
  have b := h (i-1) (i+1) (by omega) hi
  have d := h i z (by omega) h₂
  have l := h (i+1) z h₁ h₂
  have ht : 0≤ x*y*det f g (i-1) z + x*2*det f g (i-1) (i+1)+
      2*y*det f g i z+(2-x)*y*det f g (i+1) z := by positivity
  unfold det at ht ⊢
  unfold z at ht
  unfold inner
  linarith only [ht]

theorem adjacent_time (hi : i<N) (k : ℕ) :
    (4-(2-leftMass i)*(2-rightMass N (i+1)))*det (U N k) (U N (k+1)) i (i+1) +
    leftMass i*(2-rightMass N (i+1))*det (U N k) (U N (k+1)) (i-1) i ≤
      det (U N (k+1)) (U N (k+2)) i (i+1) := by
  have he : 0< i+1 := by omega
  have ht := adjacent (ordered N k) hi (x:=leftMass i) (y:=rightMass N (i+1))
    (by unfold leftMass;split <;> norm_num) (by unfold leftMass;split <;> norm_num)
    (by unfold rightMass;split <;> norm_num)
  conv_rhs =>
    rw [det,lower_row k i N,upper_row he hi (k+1),lower_row (k+1) i N,upper_row he hi k]
  exact ht

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.adjacent
#print axioms Kasumi.Buried.Moment.Higher.Optic.adjacent_time
