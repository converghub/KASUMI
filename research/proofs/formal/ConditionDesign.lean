import ConditionIslands

/-! One polynomial band in the ordinary second moment realizes the exact membership test of any finite separated union of rational intervals. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {U V : List (ℚ × ℚ)} {b : ℚ × ℚ} {x z d : ℝ}

variable {A : Train pairRange}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)

def distanceLeaf (q : ℚ) : ReadExpr :=
  .add (.mul (.add (.moment 2 0 0) (.scalar (-50))) (.scalar (1/2))) (.scalar (-q))

def patternExpr : List (ℚ × ℚ) → ReadExpr
  | [] => .scalar 1
  | b::U => .mul (.mul (distanceLeaf b.1) (distanceLeaf b.2)) (patternExpr U)

def patternBand (U : List (ℚ × ℚ)) : Constraint :=
  let W := (81:ℚ)^U.length
  ⟨patternExpr U,-W/2,W/2⟩

theorem pattern_available (U : List (ℚ × ℚ)) :
    availableAt (T (plain pairData)) (patternExpr U)=true := by
  have ht : T (plain pairData)=1/112 := by norm_num [T,plain,pairData]
  rw [ht]
  induction U with
  | nil => rfl
  | cons b U ih =>
    norm_num [patternExpr,availableAt,distanceLeaf,ih]

theorem pattern_valid (U : List (ℚ × ℚ)) :
    checked (plain pairData) [patternBand U]=true := by
  refine decide_eq_true (List.forall_mem_cons.mpr ⟨⟨pattern_available U,?_⟩,by simp⟩)
  simp only [patternBand]
  positivity

theorem distance_leaf (q : ℚ) (he : A.points=[5-d,5+d]) :
    readExpr D g y₀ α A (distanceLeaf q)=d^2-q := by
  simp only [distanceLeaf,readExpr,raw_moment D g y₀ α A 2 0 0 le_rfl]
  simp [he,testSum]
  ring

theorem pattern_eval (U : List (ℚ × ℚ)) (he : A.points=[5-d,5+d]) :
    readExpr D g y₀ α A (patternExpr U)=signProduct (d^2) U := by
  induction U with
  | nil => simp [patternExpr,readExpr,signProduct]
  | cons b U ih =>
    rw [patternExpr,readExpr,readExpr,distance_leaf D g y₀ α _ he,distance_leaf D g y₀ α _ he,
      ih,signProduct,segment]

theorem d_square (hd : d∈Set.Icc (-3:ℝ) 3) : d^2∈Set.Icc (0:ℝ) 9 :=
  ⟨sq_nonneg _,by nlinarith only [hd.1,hd.2]⟩

theorem pattern_test (h : Spread U) (hd : d∈Set.Icc (-3:ℝ) 3) (he : A.points=[5-d,5+d]) :
    inBand D g y₀ α A (patternBand U) ↔ Member U (d^2) := by
  have hb := (abs_le.mp (pattern_bound h (d_square hd))).1
  simp only [inBand,patternBand,pattern_eval D g y₀ α U he,Rat.cast_div,Rat.cast_pow,
    Rat.cast_neg,Rat.cast_ofNat,abs_le,←pattern_sign h]
  constructor
  · rintro ⟨_,hv⟩
    linarith only [hv]
  intro hv
  constructor <;> linarith only [hv,hb]

end Kasumi.Condition
#print axioms Kasumi.Condition.pattern_available
#print axioms Kasumi.Condition.pattern_valid
#print axioms Kasumi.Condition.distance_leaf
#print axioms Kasumi.Condition.pattern_eval
#print axioms Kasumi.Condition.d_square
#print axioms Kasumi.Condition.pattern_test
