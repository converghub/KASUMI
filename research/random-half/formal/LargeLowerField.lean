import LargeLowerPaid

/-! Face capacities after the boundary correction. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Layout
open Band Real
variable {J : Type} [Fintype J]
    {m h w p : ℕ} [NeZero h] [NeZero w] {d : ℝ}
    {L : Layout J m h w} (hl : L.Valid)
    (K : ∀ j, Kernel h w (L.R j) (L.T j) d) (A : Finset (Label h w))

variable {e : ℝ} (S : ∀ j, Survey (K j).H (L.guide j) L.n e)

include hl

omit [NeZero h] in
theorem amp_nonneg (x : ℕ) : 0 ≤ L.amp x :=
  sum_nonneg fun _ _ => Window.point_nonneg (hl.Xn _) _

omit [NeZero h] in
theorem path_nonneg (x : ℕ) : 0 ≤ L.path x :=
  sum_nonneg fun _ _ => Window.primitive_nonneg (hl.Xn _) (hl.X0 _) _

theorem obs_bound {y x : ℕ} (hy : y < 2*m) (hx : x < m) :
    |L.obs A y x| ≤ 1 := by
  have hs : |signs A (y,x)| = 1 := by unfold signs; split <;> simp
  rw [obs,abs_mul,hs,mul_one,abs_mul,abs_of_nonneg (Window.point_nonneg hl.Yn _),
    abs_of_nonneg (amp_nonneg hl x)]
  exact (mul_le_of_le_one_left (amp_nonneg hl x) (hl.hY y hy.le).1).trans (hl.hX x hx.le).1

theorem H_bound (hb : bill K A < 1) (hs : ∀ j, (S j).invoice A < 1) (hz : |drift h w A.card| ≤ L.z)
    {y x : ℕ} (hy : y < 2*m) (hx : x ≤ m) : |H K A y x| ≤ 1 := by
  refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (hl.hX x hx).2.1)
  · rw [abs_mul,abs_mul,abs_of_nonneg hl.eta,abs_of_nonneg (path_nonneg hl _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hl.eta) (path_nonneg hl _)
  rw [abs_mul,abs_of_nonneg (Window.point_nonneg hl.Yn _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hl.hY y hy.le).1).trans ?_
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun j _ => (S j).lift_bound A y (hs j) (bill_each K A hb j).1
    ((K j).row A y) (hl.Xn j) x

theorem V_bound (hb : bill K A < 1) (hz : |drift h w A.card| ≤ L.z)
    {y x : ℕ} (hy : y ≤ 2*m) (hx : x < m) : |V K A y x| ≤ 1 := by
  refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (hl.hX x hx.le).2.2)
  · rw [abs_mul,abs_mul,abs_of_nonneg (amp_nonneg hl x)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hz (amp_nonneg hl _))
      (hl.hY _ hy).2.2 (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hz) (amp_nonneg hl _))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_of_nonneg (Window.point_nonneg (hl.Xn j) _)]
  refine mul_le_mul_of_nonneg_left ?_ (Window.point_nonneg (hl.Xn j) _)
  refine (Window.lift_bound hl.Yn (col K A j x) ((K j).col A x)
    (fun _ => (K j).V.small A (bill_each K A hb j).2 _) y).trans ?_
  exact mul_le_of_le_one_left (hl.vert j) (hl.hY _ hy).2.1

theorem H0 (y : ℕ) : H K A y 0 = 0 := by
  have hp : L.path 0 = 0 := sum_eq_zero (fun j _ => Window.primitive_zero (hl.X0 j))
  have hu (j : J) : Window.lift (L.X j) (row K A j y) 0 = 0 :=
    Window.lift_zero (hl.X0 j) _
  simp only [H,hp,hu,sum_const_zero,mul_zero,add_zero]

theorem Hend (hb : bill K A < 1) (y : ℕ) :
    H K A y m = L.η*drift h w A.card*L.path m := by
  have hu (j : J) : Window.lift (L.X j) (row K A j y) m = 0 :=
    Window.lift_end (hl.Xn j) _ ((K j).row A y)
      (fun _ => (K j).H.small A (bill_each K A hb j).1 _) (hl.Xend j)
  simp only [H,hu,sum_const_zero,mul_zero,add_zero]

theorem V0 (x : ℕ) : V K A 0 x = 0 := by
  simp only [V,deviation,Window.primitive_zero hl.Y0,Window.lift_zero hl.Y0,
    Nat.cast_zero,mul_zero,sub_zero,sum_const_zero,add_zero]

theorem Vend (hb : bill K A < 1) (x : ℕ) : V K A (2*m) x = 0 := by
  have hu (j : J) : Window.lift L.Y (col K A j x) (2*m) = 0 :=
    Window.lift_end hl.Yn _ ((K j).col A x)
      (fun _ => (K j).V.small A (bill_each K A hb j).2 _) hl.Yend
  simp only [V,hl.last,hu,mul_zero,sum_const_zero,add_zero]

end Layout

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Layout.H_bound
#print axioms Kasumi.Grid.Large.Layout.V_bound
