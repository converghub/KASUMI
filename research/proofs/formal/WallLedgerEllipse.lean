import WallLedgerOutputs

/-! Simultaneous signed-energy and squared-distance errors are two
entries of a single compressed orthogonal projector. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork
variable {V E : Type*} [Fintype V] [Fintype E] (g : Mesh V E)

variable (h k : Vec E)

omit [Fintype V] [Fintype E] in
theorem cs {I : Type*} [Fintype I] (w x y : Vec I) (hw : ∀ i, 0 ≤ w i) :
    bil w x y ^ 2 ≤ sqN w x * sqN w y := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (cauchy_abs x y hw) 2
  rwa [sq_abs,mul_pow,len_squared x hw,len_squared y hw] at he

theorem compress : bil (R g) (Q g h) k = lost g h k := by
  calc
    _ = bil (R g) (Q g h) (P g k + Q g k) := by rw [recover]
    _ = _ := by rw [map_add,normal g (solenoidal g k),zero_add,lost]

theorem diagonal_bounds : 0 ≤ lost g h h ∧ lost g h h ≤ sqN (R g) h := by
  rw [orthogonal]
  exact ⟨sq_nonnegative _ (R_nn g),le_add_of_nonneg_left (sq_nonnegative _ (R_nn g))⟩

theorem isometry : sqN (R g) ((2:ℝ) • Q g h-h) = sqN (R g) h := by
  rw [sq_sub,sq_scale,map_smul,LinearMap.smul_apply,smul_eq_mul,compress,lost,sqN]
  ring

theorem cross :
    (2*lost g h k - bil (R g) h k)^2 ≤ sqN (R g) h * sqN (R g) k := by
  have ht := cs (R g) ((2:ℝ) • Q g h-h) k (R_nn g)
  rwa [isometry,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,compress] at ht

theorem cross_abs :
    |2*lost g h k - bil (R g) h k| ≤ Real.sqrt (sqN (R g) h * sqN (R g) k) := by
  exact (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact cross g h k))

omit [Fintype V] in
theorem ellipse_general (w r : Vec E) (hw : ∀ i, 0 < w i)
    (hr : sqN w r = bil w r h) :
    (sqN w h * bil w r k - bil w h k * bil w r h)^2 ≤
      bil w r h * (sqN w h - bil w r h) * (sqN w h * sqN w k - bil w h k ^ 2) := by
  by_cases hh : h=0
  · subst h
    simp [sqN]
  let a := sqN w h
  let x := bil w r h
  let c := bil w h k
  have ha : 0 < a := sq_pos _ _ hw hh
  have hj : bil w (a • r - x • h) (a • k - c • h) =
      a * (a * bil w r k - c*x) := by
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    unfold a c x sqN
    ring
  have hu : sqN w (a • r - x • h) = a*x*(a-x) := by
    rw [sq_sub,sq_scale,sq_scale,map_smul,map_smul,LinearMap.smul_apply,
      smul_eq_mul,smul_eq_mul,hr]
    unfold a x
    ring
  have hv : sqN w (a • k - c • h) = a*(a*sqN w k-c^2) := by
    rw [sq_sub,sq_scale,sq_scale,map_smul,map_smul,LinearMap.smul_apply,
      smul_eq_mul,smul_eq_mul,commute _ k h]
    unfold a c
    ring
  have ht := cs w (a • r - x • h) (a • k - c • h) (fun i => (hw i).le)
  rw [hj,hu,hv,mul_pow] at ht
  apply (mul_le_mul_left (sq_pos_of_pos ha)).mp
  change a^2 * (a*bil w r k-c*x)^2 ≤ a^2 * (x*(a-x)*(a*sqN w k-c^2))
  exact ht.trans_eq (by ring)

theorem ellipse :
    (sqN (R g) h * lost g h k - bil (R g) h k * lost g h h)^2 ≤
      lost g h h * (sqN (R g) h - lost g h h) *
      (sqN (R g) h * sqN (R g) k - bil (R g) h k ^ 2) := by
  rw [←compress g h k,←compress g h h]
  exact ellipse_general h k (R g) (Q g h) (R_pos g) (compress g h h).symm

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.cs
#print axioms Kasumi.WallLedger.compress
#print axioms Kasumi.WallLedger.diagonal_bounds
#print axioms Kasumi.WallLedger.isometry
#print axioms Kasumi.WallLedger.cross
#print axioms Kasumi.WallLedger.cross_abs
#print axioms Kasumi.WallLedger.ellipse_general
#print axioms Kasumi.WallLedger.ellipse
