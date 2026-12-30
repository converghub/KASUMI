import ImpactPortWorst

/-! Joint measurement using only two thermal totals. Three other readings are scalar increments from the comparison cell. Noise on the two classes of data need not have the same scale. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

abbrev Heat := Fin 5 → ℝ

def mixed (h p : ℝ) (m n j : ℕ) (x : Heat) : Heat :=
  let s := x 1 + x 2 + x 3 + x 4
  let y := samples h m n j x
  ![x 0 + s,x 0 + (1+p)*s,y 0,y 1,y 2]

def side (y : Heat) : Triple := ![y 2,y 3,y 4]

def layersFrom (h : ℝ) (m n j : ℕ) (y : Triple) : Triple :=
  let D := excess h n j y
  let e := infer h n j y
  let a := -e 0/face m
  let b := (e 1-speed h n*D)/weight m n
  ![D,2*(a+b),14*(a-b)]

def decodeMix (h p : ℝ) (m n j : ℕ) (y : Heat) : Heat :=
  let z := layersFrom h m n j (side y)
  let s := (y 1-y 0)/p
  ![y 0-s,z 0,z 1,z 2,s-z 0-z 1-z 2]

theorem side_eq (h p : ℝ) (m n j : ℕ) (x : Heat) :
    side (mixed h p m n j x) = samples h m n j x := rfl

theorem layers_from (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) (hj : 0 < j) (x : Heat) :
    layersFrom h m n j (samples h m n j x) = ![x 1,x 2,x 3] := by
  have he : -space m (x 2) (x 3)/face m = x 2/4+x 3/28 := by
    rw [space,neg_mul,neg_neg,mul_div_cancel_left₀ _ (face_bounds hm).1.ne']
  have ht : (time h m n (x 1) (x 2) (x 3)-speed h n*x 1)/weight m n = x 2/4-x 3/28 := by
    rw [time,add_sub_cancel_left,mul_div_cancel_left₀ _ (weight_bounds hm hn).1.ne']
  simp only [layersFrom,drag_observed hh hn hj,three hh hn hj]
  have ha : triple (lift h m n j x) 0 = space m (x 2) (x 3) := rfl
  have hb : triple (lift h m n j x) 1 = time h m n (x 1) (x 2) (x 3) := rfl
  rw [ha,hb,he,ht]
  funext i
  fin_cases i <;> simp <;> ring

theorem left_inverse {p : ℝ} (hp : 0 < p) (hh : 0 < h) (hm : 0 < m)
    (hn : 0 < n) (hj : 0 < j) (x : Heat) :
    decodeMix h p m n j (mixed h p m n j x) = x := by
  simp only [decodeMix,side_eq,layers_from hh hm hn hj]
  have he : (mixed h p m n j x 1 - mixed h p m n j x 0)/p = x 1+x 2+x 3+x 4 := by
    rw [div_eq_iff hp.ne']
    simp [mixed]
    ring
  rw [he]
  funext i
  fin_cases i <;> simp [mixed]
  ring

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.side_eq
#print axioms Kasumi.Impact.Port.layers_from
#print axioms Kasumi.Impact.Port.left_inverse
