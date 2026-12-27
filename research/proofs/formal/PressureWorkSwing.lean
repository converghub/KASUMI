import PressureWorkFiber
import PressureWorkNorms

/-! The exact work range under a bounded cycle perturbation. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (u : Vec E) (p : Vec V)

def speed := len (R g) (circulation g u)
def gain (s r : ℝ) := s*min s r-(min s r)^2/2
def loss (s r : ℝ) := -s*r-r^2/2
def along (a : ℝ) := (a/speed g u) • circulation g u

theorem speed_nn : 0 ≤ speed g u := norm_nonneg ..
theorem speed_sq : speed g u ^2 = sqN (R g) (circulation g u) :=
  len_squared _ (R_nn g)
theorem speed_pos : 0 < speed g u ↔ circulation g u ≠ 0 := by
  constructor
  · intro hs he
    rw [speed,he,len,sq_origin,Real.sqrt_zero] at hs
    exact lt_irrefl _ hs
  intro hn
  exact Real.sqrt_pos.2 (sq_pos _ _ (R_pos g) hn)

theorem line_free (a : ℝ) : Cyclic g (along g u a) := by
  rw [Cyclic,along,map_smul,show B g (circulation g u)=0 from free ..,smul_zero]

theorem line_work (hs : 0 < speed g u) (a : ℝ) :
    sqN (R g) (along g u a) = a^2 ∧
    increment g u (along g u a) = -speed g u*a-a^2/2 := by
  have he : sqN (R g) (along g u a)=a^2 := by
    rw [along,sq_scale,←speed_sq,←mul_pow,div_mul_cancel₀ _ hs.ne']
  refine ⟨he,?_⟩
  rw [increment,he,along,map_smul,smul_eq_mul,←sqN,←speed_sq]
  have hc := div_mul_cancel₀ a hs.ne'
  linear_combination -(speed g u) * hc

theorem gain_pos {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : 0 < gain s r := by
  have hp := lt_min hs hr
  rw [gain]
  nlinarith only [mul_le_mul_of_nonneg_right (min_le_left s r) hp.le,
    sq_pos_of_pos hp]

theorem loss_neg {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) : loss s r < 0 := by
  rw [loss]
  nlinarith only [mul_nonneg hs hr.le,sq_pos_of_pos hr]

theorem swing {z : Vec E} {r : ℝ} (hr : 0 ≤ r) (hz : sqN (R g) z ≤ r^2) :
    loss (speed g u) r ≤ increment g u z ∧ increment g u z ≤ gain (speed g u) r := by
  have ha := abs_le.mp (cauchy_abs (circulation g u) z (R_nn g))
  have ht : len (R g) z ≤ r := Real.sqrt_le_iff.mpr ⟨hr,hz⟩
  change -(speed g u*len (R g) z) ≤ _ ∧ _ ≤ speed g u*len (R g) z at ha
  rw [loss,increment,gain]
  constructor
  · linarith only [ha.2,hz,mul_le_mul_of_nonneg_left ht (speed_nn g u)]
  rw [←len_squared z (R_nn g)]
  rcases le_total (speed g u) r with h|h
  · rw [min_eq_left h]
    nlinarith only [ha.1,sq_nonneg (speed g u-len (R g) z)]
  rw [min_eq_right h]
  nlinarith only [ha.1,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht),
    sq_nonneg (r-len (R g) z)]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.speed_nn
#print axioms Kasumi.PressureWork.speed_sq
#print axioms Kasumi.PressureWork.speed_pos
#print axioms Kasumi.PressureWork.line_free
#print axioms Kasumi.PressureWork.line_work
#print axioms Kasumi.PressureWork.gain_pos
#print axioms Kasumi.PressureWork.loss_neg
#print axioms Kasumi.PressureWork.swing
