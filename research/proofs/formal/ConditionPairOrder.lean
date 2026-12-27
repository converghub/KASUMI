import ConditionSymmetric

/-! No origin restriction is necessary at N = 2, at any order. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open Buried.Moment Buried.Moment.Higher

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}

variable {p q : Pol} {n : ℕ}

theorem coordinates_two (h : o.n=2) (f : Device) (hx : Pinned o A x) :
    ∃ d : ℝ, d^2=((newtonRow o 1:ℝ)/2)^2-x ∧
      testSum A.points (power o.n f.degree f.origin 0)=
      around f.degree (pairShift o f) d := by
  obtain ⟨p,q,hh⟩ := List.length_eq_two.mp (hx.1.trans h)
  have ha := hx.2 1
  have hb := hx.2 2
  simp [hh,coeffs,put,h,realRow] at ha hb
  refine ⟨(q-p)/2,?_,?_⟩
  · rw [←ha,←hb]
    ring
  rw [hh,h,power_zero]
  simp only [testSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,around,pairShift,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,←ha]
  norm_num
  congr 2 <;> ring

theorem pair_order (h : o.n=2) (f : Device) (ha : Pinned o A x)
    (hb : Pinned o B y) (hxy : x≤y) :
    polarity (pairFlip o f)*testSum B.points (power o.n f.degree f.origin 0) ≤
      polarity (pairFlip o f)*testSum A.points (power o.n f.degree f.origin 0) := by
  obtain ⟨d,hd,he⟩ := coordinates_two h f ha
  obtain ⟨e,hv,hu⟩ := coordinates_two h f hb
  rw [he,hu,pair_flip,pair_flip]
  apply around_mono _ (abs_nonneg _) (abs_nonneg _)
  have ht : |e|^2≤|d|^2 := by
    rw [sq_abs,sq_abs,hv,hd]
    linarith only [hxy]
  nlinarith only [ht,abs_nonneg d,abs_nonneg e]

end Kasumi.Condition
#print axioms Kasumi.Condition.coordinates_two
#print axioms Kasumi.Condition.pair_order
