import SimplexEnclosure

/-! Backflow bounds from checked curved geometry, stored nodal
velocities and the actual RT increment. Every finite refinement tree
has an integer witness at the requested depth and guard exponent. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {C : Type} {n depth g : ℕ} {a b : ℤ}

theorem adaptive2 {Q : Samples C 2} (hq : Checked Q mixed2) (i : C) (U : SpeedData Q i)
    (hz : ∀ j f, Q.midSpeed i j f f = 0) (e : Labels Plane) (δ : Side Plane → ℝ)
    (c : Index Plane n → ℝ) {r : DyadicCoord} (hr : r.shift ≤ U.exponent)
    (hδ : decode r = δ (e (some 1)))
    (h : Refined (some 1) lineInts (boostNet (2^g) (outlet2 U e r)) depth a b) :
    let q := faceProfile (makeGrid Q adj2 det2) i e (some 1) δ c
    let B := traceDen 2 (Q.exponent i) U.exponent
    Enclosed a b (outletDen 2 depth g 4 B) (edgeIntegral (negativePart q)) := by
  have hh : RowSymmetric (outlet2 U e r) := net_symmetric _ _ _
  have hb := guarded_valid edge_integer g h
  have hi := bounds_scaled measure2 (by decide) edge_mean edge_divides hb hh
    (traceDen_pos _ _ _) _ (outlet_profile2 hq i U hz e δ c hr hδ)
  have he : rowMeasure (some (1:Plane)) (2+1) = ((4:ℕ):ℝ) := by
    rw [rowMeasure,show (faceRows (some (1:Plane)) (2+1)).card = 4 from rows2 _]
    norm_num [fact,Nat.factorial]
  rw [he] at hi
  exact enclose_face 2 depth g (by norm_num) (traceDen_pos _ _ _) hi

theorem adaptive3 {Q : Samples C 3} (hq : Checked Q mixed3) (i : C) (U : SpeedData Q i)
    (hz : ∀ j f, Q.midSpeed i j f f = 0) (e : Labels Space) (δ : Side Space → ℝ)
    (c : Index Space n → ℝ) {r : DyadicCoord} (hr : r.shift ≤ U.exponent)
    (hδ : decode r = δ (e (some 2)))
    (h : Refined (some 2) areaInts (boostNet (2^g) (outlet3 U e r)) depth a b) :
    let q := faceProfile (makeGrid Q adj3 det3) i e (some 2) δ c
    let B := traceDen 3 (Q.exponent i) U.exponent
    Enclosed a b (outletDen 3 depth g 30 B) (triangleIntegral (negativePart q)) := by
  have hh : RowSymmetric (outlet3 U e r) := net_symmetric _ _ _
  have hb := guarded_valid area_integer g h
  have hi := bounds_scaled measure3 (by decide) area_mean triangle_divides hb hh
    (traceDen_pos _ _ _) _ (outlet_profile3 hq i U hz e δ c hr hδ)
  have he : rowMeasure (some (2:Space)) (3+1) = ((30:ℕ):ℝ) := by
    rw [rowMeasure,show (faceRows (some (2:Space)) (3+1)).card = 15 from rows3 _]
    norm_num [fact,Nat.factorial]
  rw [he] at hi
  exact enclose_face 3 depth g (by norm_num) (traceDen_pos _ _ _) hi

end Kasumi.Simplex

#print axioms Kasumi.Simplex.adaptive2
#print axioms Kasumi.Simplex.adaptive3
