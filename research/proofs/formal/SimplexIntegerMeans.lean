import SimplexAdaptive

/-! Sorted integer formulas for the clipped affine means, with positive
denominators in all branches. The sorting network allows ties. -/
noncomputable section
namespace Kasumi.Simplex

def RatioValue (r : ℤ × ℤ) (z : ℝ) := 0 < r.2 ∧ z = (r.1 : ℝ) / r.2

def sortedEdgeRatio (a b : ℤ) : ℤ × ℤ :=
  if b ≤ 0 then (0,1) else if 0 ≤ a then (a+b,2) else (b^2,2*(b-a))

def sortedAreaRatio (a b c : ℤ) : ℤ × ℤ :=
  if c ≤ 0 then (0,1) else if 0 ≤ a then (a+b+c,3) else
  if b ≤ 0 then (c^3,3*(c-a)*(c-b)) else
    ((a+b+c)*(b-a)*(c-a)-a^3,3*(b-a)*(c-a))

def lineRatio (a b : ℤ) :=
  if a ≤ b then sortedEdgeRatio a b else sortedEdgeRatio b a

def insertThird (a b c : ℤ) :=
  if b ≤ c then sortedAreaRatio a b c else
    if a ≤ c then sortedAreaRatio a c b else sortedAreaRatio c a b

def triangleRatio (a b c : ℤ) :=
  if a ≤ b then insertThird a b c else insertThird b a c

theorem edge_ratio_sorted {a b : ℤ} (h : a ≤ b) :
    RatioValue (sortedEdgeRatio a b) (clipMean 1 a b) := by
  rw [sorted_line (by exact_mod_cast h : (a:ℝ) ≤ b),sortedLineMean,sortedEdgeRatio]
  by_cases hb : b ≤ 0
  · simp [hb,RatioValue]
  by_cases ha : 0 ≤ a
  · norm_num [ha,hb,RatioValue]
  have hp : 0 < b-a := by omega
  norm_num [ha,hb,RatioValue]
  omega

theorem area_ratio_sorted {a b c : ℤ} (h : a ≤ b) (h' : b ≤ c) :
    RatioValue (sortedAreaRatio a b c) (clipArea a b c) := by
  rw [sorted_area (by exact_mod_cast h : (a:ℝ) ≤ b) (by exact_mod_cast h'),
    sortedAreaMean,sortedAreaRatio]
  by_cases hc : c ≤ 0
  · simp [hc,RatioValue]
  by_cases ha : 0 ≤ a
  · norm_num [ha,hc,RatioValue]
  have hca : 0 < c-a := by omega
  by_cases hb : b ≤ 0
  · have hcb : 0 < c-b := by omega
    norm_num [ha,hb,hc,RatioValue]
    positivity
  · have hba : 0 < b-a := by omega
    norm_num [ha,hb,hc,RatioValue]
    positivity

theorem line_ratio (a b : ℤ) : RatioValue (lineRatio a b) (clipMean 1 a b) := by
  rw [lineRatio]
  split
  · next h => exact edge_ratio_sorted h
  · next h => rw [reverse_clip]; exact edge_ratio_sorted (le_of_not_ge h)

theorem last_clip (a b c : ℝ) : clipArea a b c = clipArea a c b := by
  rw [exchange_clip,opposite_clip,exchange_clip c]

theorem insert_ratio {a b : ℤ} (h : a ≤ b) (c : ℤ) :
    RatioValue (insertThird a b c) (clipArea a b c) := by
  rw [insertThird]
  split
  · next he => exact area_ratio_sorted h he
  · next he =>
    split
    · next ha => rw [last_clip]; exact area_ratio_sorted ha (le_of_not_ge he)
    · next ha => rw [opposite_clip,last_clip]; exact area_ratio_sorted (le_of_not_ge ha) h

theorem triangle_ratio (a b c : ℤ) : RatioValue (triangleRatio a b c) (clipArea a b c) := by
  rw [triangleRatio]
  split
  · next h => exact insert_ratio h c
  · next h => rw [exchange_clip]; exact insert_ratio (le_of_not_ge h) c

def lineInts (v : Side Plane → ℤ) := lineRatio (v none) (v (some 0))
def areaInts (v : Side Space → ℤ) := triangleRatio (v none) (v (some 0)) (v (some 1))

theorem edge_integer (v : Side Plane → ℤ) : RatioValue (lineInts v) (edgeMean v) :=
  line_ratio _ _

theorem area_integer (v : Side Space → ℤ) : RatioValue (areaInts v) (areaMean v) :=
  triangle_ratio _ _ _

end Kasumi.Simplex

#print axioms Kasumi.Simplex.edge_ratio_sorted
#print axioms Kasumi.Simplex.area_ratio_sorted
#print axioms Kasumi.Simplex.line_ratio
#print axioms Kasumi.Simplex.last_clip
#print axioms Kasumi.Simplex.insert_ratio
#print axioms Kasumi.Simplex.triangle_ratio
#print axioms Kasumi.Simplex.edge_integer
#print axioms Kasumi.Simplex.area_integer
