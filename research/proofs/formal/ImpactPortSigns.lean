import ImpactPortDistance

/-! Signed decomposition and exact cancellation test. The positive offset depends only on the two shear heats and the mesh. The sign of a single gain decides whether any positive drag can hide all errors. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

def net (h : ℝ) (n j : ℕ) := speed h n + damping h n j
def threshold (m n : ℕ) (F S : ℝ) :=
  (face m-weight m n)*(F/4)+(face m+weight m n)*(S/28)
def sumError (x : Fin 8 → ℝ) := x 5 + x 6 + x 7

theorem price_positive (hm : 0 < m) (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) :
    0 < threshold m n x y := by
  have hs : weight m n ≤ face m := div_le_self (face_bounds hm).1.le
    (by exact_mod_cast hn : (1:ℝ) ≤ n)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs) (by positivity))
    (mul_pos (add_pos (face_bounds hm).1 (weight_bounds hm hn).1) (by positivity))

theorem signed_lift (hm : 0 < m) (hn : 0 < n) (hh : 0 < h)
    {X : Fin 5 → ℝ} (hd : 0 < X 1) (hf : 0 < X 2) (hs : 0 < X 3)
    (hk : X 3 ≤ 7*X 2) (j : ℕ) :
    let e := lift h m n j X
    e 5 < 0 ∧ 0 < e 6 ∧ e 7 < 0 ∧
    e 6 ≤ h*X 1 + weight m n*(X 2/4) ∧
    |e 7| ≤ eps h j*X 1 := by
  have p := mul_neg_of_neg_of_pos (damping_bounds hh hn j).2 hd
  have ht := (speed_bounds hh hn).2.trans_le (min_le_left _ _)
  have hw := (weight_bounds hm hn).1
  refine ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos (face_bounds hm).1) (show
    0 < X 2/4+X 3/28 by positivity),add_pos_of_pos_of_nonneg
    (mul_pos (speed_pos hh hn) hd) (mul_nonneg hw.le (show 0 ≤ X 2/4-X 3/28 by
      linarith only [hk])),p,?_,?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_right ht.le hd.le)
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity : 0 ≤ X 3/28)) hw.le)
  change |damping h n j * X 1| ≤ _
  rw [abs_of_neg p,←neg_mul]
  exact mul_le_mul_of_nonneg_right (neg_le.mp (damping_bounds hh hn j).1.le) hd.le

theorem total (h : ℝ) (m n j : ℕ) (X : Fin 5 → ℝ) :
    sumError (lift h m n j X) = net h n j*X 1-threshold m n (X 2) (X 3) := by
  change space m (X 2) (X 3) + time h m n (X 1) (X 2) (X 3) + damping h n j * X 1 = _
  unfold space time net threshold
  ring

theorem cancel_iff (hm : 0 < m) (hn : 0 < n) (h : ℝ) (j : ℕ)
    {X : Fin 5 → ℝ} (hd : 0 < X 1) (hf : 0 < X 2) (hs : 0 < X 3) :
    sumError (lift h m n j X) = 0 ↔
      0 < net h n j ∧ X 1 = threshold m n (X 2) (X 3) / net h n j := by
  rw [total,sub_eq_zero,mul_comm]
  constructor
  · intro he
    have hg : 0 < net h n j :=
      pos_of_mul_pos_right (he.symm ▸ price_positive hm hn hf hs) hd.le
    exact ⟨hg,(eq_div_iff hg.ne').mpr he⟩
  exact fun he => (eq_div_iff he.1.ne').mp he.2

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.price_positive
#print axioms Kasumi.Impact.Port.signed_lift
#print axioms Kasumi.Impact.Port.total
#print axioms Kasumi.Impact.Port.cancel_iff
