import GeneralSystem
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A three-dimensional stationary medium with two possible thermal histories.
Coordinate zero is time. The common exchange law depends only on position
and the instantaneous gas energy. -/
noncomputable section
namespace Kasumi.General.Thermal
open Coupled Finset

def box : Set X := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ ∀ j : Axis, |x j.succ| ≤ 1}
def lateral (x : X) := ∃ j : Axis, |x j.succ| = 1

def beta (x : X) := (1 - (x 1)^2) * (1 - (x 2)^2) * (1 - (x 3)^2)
def base : Axis → ℝ := ![1, 4, 1]
def direction : Axis → ℝ := ![1, -1, 0]
def amplitude (b : Bool) : ℝ := if b then 1 else 0
def exchange (x : X) (u : ℝ) (i : Axis) :=
  direction i * (2 * Real.sqrt (beta x * (u - 1)))

def shift (b : Bool) (x : X) := amplitude b * (x 0)^2 * beta x
def rate (b : Bool) (x : X) (i : Axis) := direction i * (amplitude b * (2 * x 0) * beta x)

def liftField (w : Scalar) (i : Axis) : Bulk.Field where
  ρ _ := 1
  v _ := 0
  e x := base i + direction i * w x
  pressure _ := 1
  q _ := 0
  F _ := eye
  W _ := 0
  τ _ := 0

def field (b : Bool) := liftField (shift b)

theorem box_closed : IsClosed box := by
  have t : Continuous (fun x : X => x 0) := continuous_apply _
  have h : IsClosed {x : X | ∀ j : Axis, |x j.succ| ≤ 1} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply i.succ).abs continuous_const
  exact (isClosed_le continuous_const t).inter ((isClosed_le t continuous_const).inter h)

theorem beta_c1 : ContDiff ℝ 1 beta := by
  have h (j : Slot) : ContDiff ℝ 1 (fun x : X => 1 - (x j)^2) :=
    contDiff_const.sub ((contDiff_apply ℝ ℝ j).pow 2)
  exact ((h 1).mul (h 2)).mul (h 3)

theorem exchange_continuous (i : Axis) :
    Continuous (fun z : X × ℝ => exchange z.1 z.2 i) :=
  continuous_const.mul (continuous_const.mul
    (((beta_c1.continuous.comp continuous_fst).mul
      (continuous_snd.sub continuous_const)).sqrt))

theorem exchange_conservative (x : X) (u : ℝ) : ∑ i, exchange x u i = 0 := by
  simp [exchange, direction, Fin.sum_univ_three]

theorem beta_bounds {x : X} (h : x ∈ box) : 0 ≤ beta x ∧ beta x ≤ 1 := by
  have lo (j : Axis) : 0 ≤ 1 - (x j.succ)^2 :=
    sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (h.2.2 j))
  have hi (j : Axis) : 1 - (x j.succ)^2 ≤ 1 := sub_le_self 1 (sq_nonneg _)
  exact ⟨mul_nonneg (mul_nonneg (lo 0) (lo 1)) (lo 2),
    mul_le_one₀ (mul_le_one₀ (hi 0) (lo 1) (hi 1)) (lo 2) (hi 2)⟩

theorem beta_lateral {x : X} (h : lateral x) : beta x = 0 := by
  obtain ⟨j,hj⟩ := h
  have e : (x j.succ)^2 = 1 := by rw [← sq_abs, hj, one_pow]
  fin_cases j
  · change (x 1)^2 = 1 at e
    simp [beta,e]
  · change (x 2)^2 = 1 at e
    simp [beta,e]
  · change (x 3)^2 = 1 at e
    simp [beta,e]

variable (b : Bool) (i : Axis)

theorem shift_bounds {x : X} (h : x ∈ box) : 0 ≤ shift b x ∧ shift b x ≤ 1 := by
  have ht : (x 0)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr
    ((abs_of_nonneg h.1).trans_le h.2.1)
  obtain ⟨hl,hu⟩ := beta_bounds h
  cases b
  · simp [shift, amplitude]
  · simp only [shift, amplitude, if_true, one_mul]
    exact ⟨mul_nonneg (sq_nonneg _) hl, mul_le_one₀ ht hl hu⟩

theorem positive {x : X} (h : x ∈ box) : 0 < (field b i).e x := by
  obtain ⟨hl,hu⟩ := shift_bounds b h
  fin_cases i <;> norm_num [field, liftField, base, direction] <;> linarith

theorem orientation (x : X) : jac ((field b i).F x) = 1 := by
  change jac eye = 1
  rw [← shear_initial, shear_volume]

theorem exchange_eq_rate {x : X} (h : x ∈ box) :
    exchange x ((field b 0).e x) i = rate b x i := by
  have hx := mul_nonneg h.1 (beta_bounds h).1
  cases b
  · simp [field, liftField, shift, amplitude, exchange, rate, base, direction]
  · have hs : beta x * ((field true 0).e x - 1) = (x 0 * beta x)^2 := by
      simp [field, liftField, shift, amplitude, direction, base]
      ring
    rw [exchange, hs, Real.sqrt_sq hx, rate]
    simp [amplitude, mul_assoc]


theorem shift_zero (x : X) (h : x 0 = 0 ∨ lateral x) : shift b x = 0 := by
  rcases h with ht | hs
  · simp [shift, ht]
  · simp [shift, beta_lateral hs]

theorem shift_c1 : ContDiff ℝ 1 (shift b) :=
  (contDiff_const.mul ((contDiff_apply ℝ ℝ (0 : Slot)).pow 2)).mul beta_c1

theorem shift_dx (x : X) :
    dx 0 (shift b) x = amplitude b * (2 * x 0) * beta x := by
  apply (along ((shift_c1 b).differentiable le_rfl x) 0).unique
  have hb (s : ℝ) : beta (ray 0 x s) = beta x := by
    simp +decide [beta, ray, basis, Pi.single_apply]
  simp only [shift, hb]
  simpa [ray, basis] using
    ((((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).pow 2).const_mul (amplitude b)).mul_const
      (beta x)

theorem shift_equation (x : X) (h : x ∈ box) :
    dx 0 (shift b) x = 2 * Real.sqrt (beta x * shift b x) := by
  rw [shift_dx]
  simpa [exchange, field, liftField, rate, base, direction] using
    (exchange_eq_rate b 0 h).symm

variable (w : Scalar)

theorem lift_energy_c1 (hw : ContDiff ℝ 1 w) : ContDiff ℝ 1 (liftField w i).e :=
  contDiff_const.add (contDiff_const.mul hw)

theorem lift_thermal_c1 (hw : ContDiff ℝ 1 w) (k : Slot) :
    ContDiff ℝ 1 ((liftField w i).thermal k) :=
  ((contDiff_const (c := (liftField w i).mass k 0)).mul (lift_energy_c1 i w hw)).add
    (contDiff_const (c := (Fin.cases 0 ((liftField w i).q 0) k : ℝ)))

theorem lift_total_eq : (liftField w i).total = (liftField w i).thermal := by
  funext k x
  simp [Bulk.Field.total, Bulk.Field.kinetic, liftField]

theorem lift_regular (hw : ContDiff ℝ 1 w) (x : X) : (liftField w i).Regular x where
  potential := differentiableAt_const _
  velocity _ := differentiableAt_const _
  deform _ _ := differentiableAt_const _
  m k := differentiableAt_const ((liftField w i).mass k x)
  p j k := differentiableAt_const ((liftField w i).momentum j k x)
  u k := (lift_thermal_c1 i w hw k).differentiable le_rfl x

theorem lift_thermal_rate (hw : ContDiff ℝ 1 w) (x : X) :
    divergence (liftField w i).thermal x = direction i * dx 0 w x := by
  have hs (j : Axis) : (liftField w i).thermal j.succ = 0 := by
    funext z
    simp [Bulk.Field.thermal, Bulk.Field.mass, liftField]
  have ht : (liftField w i).thermal 0 = (liftField w i).e := by
    funext z
    simp [Bulk.Field.thermal, Bulk.Field.mass, liftField]
  unfold divergence
  rw [Fin.sum_univ_succ, ht]
  have hz (j : Axis) : dx j.succ ((liftField w i).thermal j.succ) x = 0 := by
    rw [hs]
    simp [dx]
  simp only [hz, sum_const_zero, add_zero]
  apply (along ((lift_energy_c1 i w hw).differentiable le_rfl x) 0).unique
  exact ((along (hw.differentiable le_rfl x) 0).const_mul (direction i)).const_add (base i)

theorem energy_c1 : ContDiff ℝ 1 (field b i).e :=
  lift_energy_c1 i _ (shift_c1 b)

theorem thermal_rate (x : X) : divergence (field b i).thermal x = rate b x i := by
  rw [field, lift_thermal_rate i _ (shift_c1 b), shift_dx, rate]

end Kasumi.General.Thermal
#print axioms Kasumi.General.Thermal.box_closed
#print axioms Kasumi.General.Thermal.beta_c1
#print axioms Kasumi.General.Thermal.exchange_continuous
#print axioms Kasumi.General.Thermal.exchange_conservative
#print axioms Kasumi.General.Thermal.beta_bounds
#print axioms Kasumi.General.Thermal.beta_lateral
#print axioms Kasumi.General.Thermal.shift_bounds
#print axioms Kasumi.General.Thermal.positive
#print axioms Kasumi.General.Thermal.orientation
#print axioms Kasumi.General.Thermal.exchange_eq_rate
#print axioms Kasumi.General.Thermal.shift_zero
#print axioms Kasumi.General.Thermal.shift_c1
#print axioms Kasumi.General.Thermal.shift_dx
#print axioms Kasumi.General.Thermal.shift_equation
#print axioms Kasumi.General.Thermal.lift_energy_c1
#print axioms Kasumi.General.Thermal.lift_thermal_c1
#print axioms Kasumi.General.Thermal.lift_total_eq
#print axioms Kasumi.General.Thermal.lift_regular
#print axioms Kasumi.General.Thermal.lift_thermal_rate
#print axioms Kasumi.General.Thermal.energy_c1
#print axioms Kasumi.General.Thermal.thermal_rate
