import quad_window_ledger
import quad_plan

/-! Exact propagation of a rectangular error set through the signed heat balance. -/
noncomputable section

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

namespace Dual

variable {K : Type*} [Field K] [LinearOrder K] {n : ℕ}

/-- Multipliers from the three moment errors to the eight tested entries. -/
def column (R M x : K) (j : Fin 3) : Fin 8 → K :=
  ![Window.changes R M x 1 0 0, Window.changes R M x 0 1 0, Window.changes R M x 0 0 1] j

def pair (w f : Fin n → K) := ∑ i, w i * f i

def row (R M x : K) (i : Fin 8) : Fin 3 → K :=
  fun j => column R M x j i

def back (R M x : K) (w : Fin 8 → K) : Fin 3 → K := fun j => pair w (column R M x j)

def boxCost (w e : Fin n → K) := ∑ i, |w i| * e i

theorem change_eq (R M x : K) (z : Fin 3 → K) (i : Fin 8) :
    Window.changes R M x (z 0) (z 1) (z 2) i = pair (row R M x i) z := by
  fin_cases i <;> simp [pair,Fin.sum_univ_succ,row,column,Window.changes,add_assoc]

omit [LinearOrder K] in
theorem pair_sub (w a b : Fin n → K) :
    pair w a - pair w b = pair w (a-b) := by
  simp [pair,mul_sub,Finset.sum_sub_distrib]

theorem adjoint (R M x : K) (w : Fin 8 → K) (z : Fin 3 → K) :
    pair w (Window.changes R M x (z 0) (z 1) (z 2)) = pair (back R M x w) z := by
  have hr : Window.changes R M x (z 0) (z 1) (z 2) = fun i => pair (row R M x i) z :=
    funext (change_eq R M x z)
  rw [hr]
  simp only [back,pair,row,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem pair_cast (v f : Fin n → ℚ) :
    ((pair v f:ℚ):ℝ) = pair (fun i => (v i:ℝ)) (fun i => (f i:ℝ)) := by
  simp [pair]

theorem exposure_cast (R s : ℚ) :
    ((Window.exposure R s:ℚ):ℝ) = Window.exposure (R:ℝ) s := by
  simp [Window.exposure,Window.primitive]

theorem changes_cast (R M x a b c : ℚ) (i : Fin 8) :
    ((Window.changes R M x a b c i:ℚ):ℝ) = Window.changes (R:ℝ) M x a b c i := by
  fin_cases i <;> simp [Window.changes,exposure_cast,Window.speed]

theorem column_cast (R M x : ℚ) (j : Fin 3) (i : Fin 8) :
    ((column R M x j i:ℚ):ℝ) = column (R:ℝ) M x j i := by
  fin_cases j <;> simp [column,changes_cast]

theorem row_cast (R M x : ℚ) (i : Fin 8) :
    (fun j => ((row R M x i j:ℚ):ℝ)) = row (R:ℝ) M x i := funext fun j => column_cast _ _ _ j i

theorem back_cast (R M x : ℚ) (w : Fin 8 → ℚ) :
    (fun j => ((back R M x w j:ℚ):ℝ)) = back (R:ℝ) M x (fun i => (w i:ℝ)) := by
  funext j
  simp only [back,pair_cast,column_cast]

theorem box_cast (w e : Fin n → ℚ) :
    ((boxCost w e:ℚ):ℝ) = boxCost (fun i => (w i:ℝ)) (fun i => (e i:ℝ)) := by simp [boxCost]

theorem support (w : Fin n → ℝ) {z e : Fin n → ℝ} (he : ∀ i, |z i| ≤ e i) :
    |pair w z| ≤ boxCost w e := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he _) (abs_nonneg _)

def corner (w e : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if w i < 0 then -(e i) else e i

theorem corner_mem (w : Fin n → ℝ) {e : Fin n → ℝ} (h : ∀ i, 0 ≤ e i) :
    ∀ i, |corner w e i| ≤ e i := by
  intro i
  simp only [corner]
  split <;> simp [abs_of_nonneg (h i)]

theorem support_eq (w e : Fin n → ℝ) : pair w (corner w e) = boxCost w e := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w i < 0
  · simp [corner,h,abs_of_neg h]
  simp [corner,h,abs_of_nonneg (not_lt.mp h)]

/-- The exact radius given independent moment error intervals. -/
theorem best (w : Fin n → ℝ) {e : Fin n → ℝ} (h : ∀ i, 0 ≤ e i) (b : ℝ) :
    (∀ z, (∀ i, |z i| ≤ e i) → |pair w z| ≤ b) ↔ boxCost w e ≤ b := by
  refine ⟨fun k => ?_,fun k _ g => (support w g).trans k⟩
  rw [← support_eq]
  exact (le_abs_self _).trans (k _ (corner_mem w h))

theorem report_iff (R M x : ℝ) (w : Fin 8 → ℝ) {e : Fin 3 → ℝ} (h : ∀ i, 0 ≤ e i)
    (b : ℝ) :
    (∀ z : Fin 3 → ℝ, (∀ i, |z i| ≤ e i) →
      |pair w (Window.changes R M x (z 0) (z 1) (z 2))| ≤ b) ↔
      boxCost (back R M x w) e ≤ b := by
  simp only [adjoint]
  exact best _ h b

end Dual

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

namespace Dual

def multiplier {K : Type*} [Field K] [LinearOrder K] (R M x : K) :=
  2*(x^2-1)^3/(9*x*(x^2+2)) * Window.exposure R (M-x)
def mixed {K : Type*} [Field K] (R x : K) :=
  -8*(16*R/15)^2*x*(Window.speed x true + Window.speed x false)
def high {K : Type*} [Field K] (R x : K) :=
  5*(16*R/15)^2*((Window.speed x true)^2+(Window.speed x false)^2)
def temporal {K : Type*} [Field K] (R : K) := 4*(16*R/15)^3

variable {K : Type*} [Field K] [LinearOrder K]

theorem formula (R M x : K) (w : Fin 8 → K) :
    back R M x w =
      ![w 0 * multiplier R M x + w 1 * mixed R x,
        w 1 * high R x,(w 1-w 5)*temporal R] := by
  funext i
  fin_cases i <;> simp [back,pair,Fin.sum_univ_succ,column,Window.changes,
    multiplier,mixed,high,temporal,sub_eq_add_neg,add_mul]

theorem whole (R M x : K) :
    back R M x 1 = ![multiplier R M x + mixed R x,high R x,0] := by
  rw [formula]
  simp

variable {R M x : ℝ}

theorem trace_positive (hr : 0 < R) (s : ℝ) : 0 < Window.exposure R s := by
  rw [← Window.trace_integral hr]
  have hf : Continuous (fun t => Window.bump R t * Window.bump R (s*t)) :=
    (Window.bump_smooth _).continuous.mul
      ((Window.bump_smooth _).continuous.comp (continuous_const.mul continuous_id))
  refine integral_pos_of_integrable_nonneg_nonzero (x:=0) hf ?_ ?_ ?_
  · apply hf.integrable_of_hasCompactSupport
    refine HasCompactSupport.intro (isCompact_Icc (a:=-R) (b:=R)) ?_
    intro y hy
    rw [Window.bump_vanish hr ?_, zero_mul]
    exact le_of_not_ge fun h => hy (abs_le.mp h)
  · exact fun t => mul_nonneg (Window.bump_range _ _).1 (Window.bump_range _ _).1
  · simp [Window.bump]

theorem multiplier_positive (hr : 0 < R) (hx : 1 < x) (M : ℝ) :
    0 < multiplier R M x :=
  mul_pos (heat_pos hx) (trace_positive hr _)

theorem temporal_positive (hr : 0 < R) : 0 < temporal R := by unfold temporal; positivity

theorem high_positive (hr : 0 < R) (hx : 1 < x) : 0 < high R x := by
  have : 0 < x := one_pos.trans hx
  unfold high
  rw [show Window.speed x false = x from rfl]
  positivity

theorem temporal_test (hr : 0 < R) (w : Fin 8 → ℝ) :
    back R M x w 2 = 0 ↔ w 1 = w 5 := by
  rw [formula]
  change (w 1 - w 5) * temporal R = 0 ↔ _
  simp [mul_eq_zero,sub_eq_zero,(temporal_positive hr).ne']

theorem kernel (hr : 0 < R) (hx : 1 < x) (w : Fin 8 → ℝ) :
    back R M x w = 0 ↔ w 0 = 0 ∧ w 1 = 0 ∧ w 5 = 0 := by
  constructor
  · intro h
    have g := (temporal_test (M:=M) (x:=x) hr w).mp (congrFun h 2)
    rw [formula] at h
    have h₁ : w 1 * high R x = 0 := congrFun h 1
    have e₁ := (mul_eq_zero.mp h₁).resolve_right (high_positive hr hx).ne'
    have h₀ : w 0 * multiplier R M x + w 1 * mixed R x = 0 := congrFun h 0
    rw [e₁,zero_mul,add_zero] at h₀
    exact ⟨(mul_eq_zero.mp h₀).resolve_right (multiplier_positive hr hx M).ne',e₁,g.symm.trans e₁⟩
  intro h
  rw [formula,h.1,h.2.1,h.2.2]
  funext i
  fin_cases i <;> simp

theorem injective (hr : 0 < R) (hx : 1 < x) (M : ℝ) :
    Function.Injective (fun z : Fin 3 → ℝ => Window.changes R M x (z 0) (z 1) (z 2)) := by
  intro u v h
  have h₀ : multiplier R M x * u 0 = multiplier R M x * v 0 := congrFun h 0
  have h₁ : mixed R x * u 0 + high R x * u 1 + temporal R * u 2 =
      mixed R x * v 0 + high R x * v 1 + temporal R * v 2 := congrFun h 1
  have h₂ : -(temporal R) * u 2 = -(temporal R) * v 2 := congrFun h 5
  have c := mul_left_cancel₀ (multiplier_positive hr hx M).ne' h₀
  have d := mul_left_cancel₀ (neg_ne_zero.mpr (temporal_positive hr).ne') h₂
  rw [c,d] at h₁
  have e := mul_left_cancel₀ (high_positive hr hx).ne' (add_left_cancel (add_right_cancel h₁))
  funext i
  fin_cases i
  · exact c
  · exact e
  · exact d

end Dual

end Kasumi.Drive.Measurement

end

#print axioms Kasumi.Drive.Measurement.Dual.change_eq
#print axioms Kasumi.Drive.Measurement.Dual.pair_sub
#print axioms Kasumi.Drive.Measurement.Dual.adjoint
#print axioms Kasumi.Drive.Measurement.Dual.pair_cast
#print axioms Kasumi.Drive.Measurement.Dual.exposure_cast
#print axioms Kasumi.Drive.Measurement.Dual.changes_cast
#print axioms Kasumi.Drive.Measurement.Dual.column_cast
#print axioms Kasumi.Drive.Measurement.Dual.row_cast
#print axioms Kasumi.Drive.Measurement.Dual.back_cast
#print axioms Kasumi.Drive.Measurement.Dual.box_cast
#print axioms Kasumi.Drive.Measurement.Dual.support
#print axioms Kasumi.Drive.Measurement.Dual.corner_mem
#print axioms Kasumi.Drive.Measurement.Dual.support_eq
#print axioms Kasumi.Drive.Measurement.Dual.best
#print axioms Kasumi.Drive.Measurement.Dual.report_iff
#print axioms Kasumi.Drive.Measurement.Dual.formula
#print axioms Kasumi.Drive.Measurement.Dual.whole
#print axioms Kasumi.Drive.Measurement.Dual.trace_positive
#print axioms Kasumi.Drive.Measurement.Dual.multiplier_positive
#print axioms Kasumi.Drive.Measurement.Dual.temporal_positive
#print axioms Kasumi.Drive.Measurement.Dual.high_positive
#print axioms Kasumi.Drive.Measurement.Dual.temporal_test
#print axioms Kasumi.Drive.Measurement.Dual.kernel
#print axioms Kasumi.Drive.Measurement.Dual.injective
