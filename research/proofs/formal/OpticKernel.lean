import OpticPath

/-! Order-two total positivity on a reflected path. Only one crossed pair can be negative, and a diagonal contribution pays for it. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}

def det (f g : ℕ → ℝ) (i j : ℕ) := f i*g j-g i*f j
def Ordered (N : ℕ) (f g : ℕ → ℝ) := ∀ i j, i≤j → j≤N → 0≤det f g i j

theorem swap (f g : ℕ → ℝ) (i j : ℕ) : det f g i j= -det f g j i := by
  unfold det;ring

theorem neutral (f g : ℕ → ℝ) (i : ℕ) : det f g i i=0 := by unfold det;ring

theorem crossed (h : Ordered N f g) (hi : i<j) (hj : j≤N)
    (ha : 0≤x) (ha' : x≤1) (hb : 0≤y) (hb' : y≤1) :
    0≤4*det f g i j + (2-x)*(2-y)*det f g (i+1) (j-1) := by
  have he := h i j hi.le hj
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with ht|ht
  · subst j
    rw [show i.succ-1=i by omega,swap f g (i+1)]
    have hs : 0≤4-(2-x)*(2-y) := by nlinarith [mul_le_mul_of_nonneg_left hb' ha]
    linarith only [mul_nonneg hs he]
  exact add_nonneg (by positivity) (mul_nonneg
    (mul_nonneg (by linarith) (by linarith)) (h _ _ (by omega) (by omega)))

theorem interior_pair (h : Ordered N f g) (hi : i<j) (hj : j≤N)
    (ha : 0≤x) (ha' : x≤1) (hb : 0≤y) (hb' : y≤1) :
    0≤ inner f x (i-1) i (i+1)*inner g y (min (j+1) N) j (j-1)-
      inner g x (i-1) i (i+1)*inner f y (min (j+1) N) j (j-1) := by
  have he : 0≤2-x := by linarith
  have hf : 0≤2-y := by linarith
  let z := min (j+1) N
  have h₁ : i+1≤z := by unfold z;omega
  have h₂ : z≤N := min_le_right _ _
  have a := h (i-1) z (by omega) h₂
  have b := h (i-1) j (by omega) hj
  have c := h (i-1) (j-1) (by omega) (by omega)
  have d := h i z (by omega) h₂
  have e := h i (j-1) (by omega) (by omega)
  have l := h (i+1) z h₁ h₂
  have r := h (i+1) j (by omega) hj
  have hc := crossed h hi hj ha ha' hb hb'
  have ht : 0≤ x*y*det f g (i-1) z + x*2*det f g (i-1) j +
      x*(2-y)*det f g (i-1) (j-1) + 2*y*det f g i z+2*(2-y)*det f g i (j-1)+
      (2-x)*y*det f g (i+1) z+(2-x)*2*det f g (i+1) j := by positivity
  unfold det at ht hc
  unfold inner
  unfold z at ht
  linarith only [ht,hc]

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.swap
#print axioms Kasumi.Buried.Moment.Higher.Optic.neutral
#print axioms Kasumi.Buried.Moment.Higher.Optic.crossed
#print axioms Kasumi.Buried.Moment.Higher.Optic.interior_pair
