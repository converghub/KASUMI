import quad_gram

noncomputable section

/-! Independent moment uncertainties, optimized linear observables and exact aggregates. -/

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Quadrature.Numeric Dual

namespace Trial
variable (q : Trial)

def waveNumber : Fin 3 → ℚ := ![-q.Z/q.x,q.Y/q.x,-4]

/-- Exact primitive moments in the order used by Window.values. -/
def exactVector : Fin 3 → ℝ :=
  let f := Window.moment q.R
  let a := - (q.Z:ℝ) / q.x
  let b := (q.Y:ℝ)/q.x
  ![f a*f b,f (2*a)*f (2*b),f (-4)]

/-- Separate precisions can be chosen for the three inputs. -/
def numerical (j : Fin 3 → ℕ) : Fin 3 → ℚ :=
  ![Gram.lower q.R (q.waveNumber 0) (q.waveNumber 1) (j 0),
    Gram.upper q.R (2*q.waveNumber 0) (2*q.waveNumber 1) (j 1),
    Gram.timeMoment q.R (j 2)]

def transverse : ℚ := if q.Y = 0 ∧ q.Z = 0 then 0 else 1

def active : Fin 3 → ℚ := ![q.transverse,q.transverse,1]

def radii (j : Fin 3 → ℕ) (i : Fin 3) := q.active i * unit (j i)

theorem active_nonneg (i : Fin 3) : 0 ≤ q.active i := by
  fin_cases i <;> simp [active,transverse] <;> split <;> norm_num

theorem radii_nonneg (j : Fin 3 → ℕ) (i : Fin 3) : 0 ≤ q.radii j i :=
  mul_nonneg (q.active_nonneg i) (unit_pos _).le

theorem evaluated (j : Fin 3 → ℕ) (i : Fin 3) :
    |q.exactVector i - (q.numerical j i:ℝ)| ≤ (q.radii j i:ℝ) := by
  have h₀ := Gram.lower_spec q.R (q.waveNumber 0) (q.waveNumber 1) (j 0)
  have h₁ := (Gram.upper_enclosure q.R (2*q.waveNumber 0) (2*q.waveNumber 1) (j 1)).2
  have h₂ := Gram.time_spec q.R (j 2)
  fin_cases i
  · by_cases hz : q.Y = 0 ∧ q.Z = 0
    · simp [exactVector,numerical,waveNumber,radii,active,transverse,hz.1,hz.2,Window.moment_zero,
        Gram.lower_zero,pow_two]
    simpa [exactVector,numerical,radii,active,transverse,hz,waveNumber,unit_cast] using h₀
  · by_cases hz : q.Y = 0 ∧ q.Z = 0
    · simp [exactVector,numerical,waveNumber,radii,active,transverse,hz.1,hz.2,Window.moment_zero,
        Gram.upper_zero,pow_two]
    simpa [exactVector,numerical,radii,active,transverse,hz,waveNumber,unit_cast] using h₁
  · simpa [exactVector,numerical,radii,active,unit_cast] using h₂

def evaluate (d : Read) (u : Fin 3 → ℚ) :=
  Window.values q.R q.M q.b q.a q.x (u 0) (u 1) (u 2) (d 0) (d 1) (d 2)

def fast (d : Read) (j : Fin 3 → ℕ) := q.evaluate d (q.numerical j)
def loss (j : Fin 3 → ℕ) (i : Fin 8) := boxCost (row q.R q.M q.x i) (q.radii j)
def supportCost (j : Fin 3 → ℕ) (w : Fin 8 → ℚ) := boxCost (back q.R q.M q.x w) (q.radii j)
def summed (j : Fin 3 → ℕ) := ∑ i, q.loss j i

def residuals (u : Fin 3 → ℚ) : Fin 3 → ℝ := fun i => q.exactVector i - (u i:ℝ)

theorem difference (d : Read) (u : Fin 3 → ℚ) :
    Window.ledger q.R q.M q.Y q.Z q.b q.a q.x (observed d) -
      (fun i => (q.evaluate d u i:ℝ)) =
    Window.changes (q.R:ℝ) q.M q.x (q.residuals u 0) (q.residuals u 1) (q.residuals u 2) := by
  simp only [evaluate,Window.cast_values,Window.ledger,observed,Window.values_difference]
  rfl

theorem individual (d : Read) (j : Fin 3 → ℕ) (i : Fin 8) :
    |Window.ledger q.R q.M q.Y q.Z q.b q.a q.x (observed d) i -
      (q.fast d j i:ℝ)| ≤ (q.loss j i:ℝ) := by
  have e := congrFun (q.difference d (q.numerical j)) i
  rw [Pi.sub_apply,change_eq _ _ _ (q.residuals (q.numerical j))] at e
  rw [fast,e,loss,box_cast,row_cast]
  exact support _ (q.evaluated j)

theorem weighted (d : Read) (j : Fin 3 → ℕ) (w : Fin 8 → ℚ) :
    |pair (fun i => (w i:ℝ)) (Window.ledger q.R q.M q.Y q.Z q.b q.a q.x (observed d)) -
      ((pair w (q.fast d j):ℚ):ℝ)| ≤ (q.supportCost j w:ℝ) := by
  rw [pair_cast,fast,pair_sub,q.difference,adjoint _ _ _ _ (q.residuals (q.numerical j)),
    supportCost,box_cast,back_cast]
  exact support _ (q.evaluated j)

end Trial

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Dual Quadrature.Numeric

namespace Dual

def allCost {K : Type*} [Field K] [LinearOrder K] (R M x : K) (e : Fin 3 → K) :=
  ∑ i, boxCost (row R M x i) e

def joint {K : Type*} [Field K] [LinearOrder K] (R M x : K) (z : Fin 3 → K) :=
  ∑ i, |Window.changes R M x (z 0) (z 1) (z 2) i|

theorem cost_formula {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (R M x : K) (e : Fin 3 → K) :
    allCost R M x e =
      (|multiplier R M x| + |mixed R x|)*e 0 + |high R x| * e 1 + 2*|temporal R| * e 2 := by
  have h (i : Fin 8) : boxCost (row R M x i) e =
      |row R M x i 0| * e 0 + (|row R M x i 1| * e 1 + |row R M x i 2| * e 2) := by
    simp [boxCost,Fin.sum_univ_succ]
  simp only [allCost,h,Fin.sum_univ_succ]
  simp [row,column,Window.changes,multiplier,mixed,high,temporal]
  ring

theorem magnitude_corner (w : Fin 3 → ℝ) {e : Fin 3 → ℝ} (h : ∀ i, 0 ≤ e i)
    (i : Fin 3) : |corner w e i| = e i := by
  simp only [corner]
  split <;> simp [abs_of_nonneg (h i)]

theorem upper (R M x : ℝ) {z e : Fin 3 → ℝ} (h : ∀ i, |z i| ≤ e i) :
    joint R M x z ≤ allCost R M x e := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [change_eq _ _ _ z]
  exact support _ h

theorem joint_corner (R M x : ℝ) {e : Fin 3 → ℝ} (h : ∀ i, 0 ≤ e i) :
    joint R M x (corner (row R M x 1) e) = allCost R M x e := by
  let z := corner (row R M x 1) e
  have hz : ∀ i, |z i| = e i := magnitude_corner _ h
  refine Finset.sum_congr rfl fun i _ => ?_
  change |Window.changes R M x (z 0) (z 1) (z 2) i| = _
  by_cases i1 : i = 1
  · rw [i1,change_eq _ _ _ z]
    change |pair (row R M x 1) (corner (row R M x 1) e)| = _
    rw [support_eq,abs_of_nonneg]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (h j))
  fin_cases i <;> first
  | exact False.elim (i1 rfl)
  | simp [boxCost,row,column,Window.changes,Fin.sum_univ_succ,abs_mul,hz]

theorem least (R M x : ℝ) {e : Fin 3 → ℝ} (h : ∀ i, 0 ≤ e i) (s : ℝ) :
    (∀ z : Fin 3 → ℝ, (∀ i, |z i| ≤ e i) → joint R M x z ≤ s) ↔
      allCost R M x e ≤ s := by
  refine ⟨fun f => ?_,fun k _ g => (upper R M x g).trans k⟩
  rw [← joint_corner R M x h]
  exact f _ (corner_mem _ h)

theorem hom (R M x : ℚ) (e : Fin 3 → ℚ) (δ : ℚ) :
    allCost R M x (fun i => e i * δ) = allCost R M x e * δ := by
  simp [allCost,boxCost,Finset.sum_mul,mul_assoc]

theorem sum_tighter (R M x : ℝ) {e : Fin 3 → ℝ} (h : ∀ i, 0 ≤ e i) :
    boxCost (back R M x 1) e + 2*|temporal R| * e 2 ≤ allCost R M x e := by
  rw [whole,cost_formula]
  simp [boxCost,Fin.sum_univ_succ]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (h 0)

end Dual

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Dual Quadrature.Numeric

namespace Trial
variable (q : Trial)

theorem summed_eq (j : Fin 3 → ℕ) :
    q.summed j = allCost q.R q.M q.x (q.radii j) := rfl

theorem summed_cast (j : Fin 3 → ℕ) :
    (q.summed j:ℝ) = allCost (q.R:ℝ) q.M q.x (fun i => (q.radii j i:ℝ)) := by
  simp [summed,loss,box_cast,row_cast,allCost]

theorem optimal (j : Fin 3 → ℕ) (s : ℝ) :
    (∀ z : Fin 3 → ℝ, (∀ i, |z i| ≤ (q.radii j i:ℝ)) → Dual.joint (q.R:ℝ) q.M q.x z ≤ s) ↔
      (q.summed j:ℝ) ≤ s := by
  rw [q.summed_cast]
  exact Dual.least q.R q.M q.x (e:=fun i => (q.radii j i:ℝ)) (fun i => Rat.cast_nonneg.mpr (q.radii_nonneg j i)) s

def price := allCost q.R q.M q.x q.active

def bits (τ : ℚ) := strictBitCount q.price τ

theorem price_nonneg : 0 ≤ q.price :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (q.active_nonneg _)

theorem uniform (n : ℕ) : q.summed (fun _ => n) = q.price / 2^n := by
  rw [q.summed_eq]
  unfold radii
  rw [hom]
  simp [price,unit,div_eq_mul_inv]

theorem uniform_iff (n : ℕ) {τ : ℚ} (ht : 0 < τ) :
    q.bits τ ≤ n ↔ q.summed (fun _ => n) < τ := by
  rw [bits,strictBitCount_iff q.price_nonneg ht,q.uniform]

theorem uniform_spec {τ : ℚ} (ht : 0 < τ) :
    q.summed (fun _ => q.bits τ) < τ := (q.uniform_iff _ ht).mp le_rfl

theorem loss_nonneg (j : Fin 3 → ℕ) (i : Fin 8) : 0 ≤ q.loss j i :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (q.radii_nonneg j _)

theorem sum_bound (d : Read) (j : Fin 3 → ℕ) :
    (∑ i, |Window.ledger q.R q.M q.Y q.Z q.b q.a q.x (observed d) i -
        (q.fast d j i:ℝ)|) ≤ (q.summed j:ℝ) := by
  rw [summed,Rat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => q.individual d j i)

end Trial

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Dual Quadrature.Numeric

namespace Trial
variable (q : Trial)

/-- A requested functional can include an independent coefficient on the
first transverse moment, for example reversible work in the outflow. -/
def adjust {K : Type*} [Field K] (w : Fin 3 → K) (β : K) : Fin 3 → K :=
  ![w 0+β,w 1,w 2]

def weights (w : Fin 8 → ℚ) (β : ℚ) := adjust (back q.R q.M q.x w) β

def component (j : Fin 3 → ℕ) (i : Fin 3) :=
  if i = 0 then Gram.lower q.R (q.waveNumber 0) (q.waveNumber 1) (j 0)
  else if i = 1 then Gram.upper q.R (2*q.waveNumber 0) (2*q.waveNumber 1) (j 1)
  else Gram.timeMoment q.R (j 2)

theorem component_eq (j : Fin 3 → ℕ) (i : Fin 3) : q.component j i = q.numerical j i := by
  fin_cases i <;> simp [component,numerical]

def skip (v : Fin 3 → ℚ) (j : Fin 3 → ℕ) :=
  ∑ i, if v i = 0 then 0 else v i * q.component j i

theorem skip_eq (v : Fin 3 → ℚ) (j : Fin 3 → ℕ) :
    q.skip v j = pair v (q.numerical j) := by
  unfold skip pair
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [q.component_eq]
  split <;> simp_all

def compute (d : Read) (w : Fin 8 → ℚ) (β : ℚ) (j : Fin 3 → ℕ) :=
  pair w (q.evaluate d 0) + q.skip (q.weights w β) j

def error (w : Fin 8 → ℚ) (β : ℚ) (j : Fin 3 → ℕ) :=
  boxCost (q.weights w β) (q.radii j)

theorem adjust_spec {K : Type*} [Field K] (w u : Fin 3 → K) (β : K) :
    pair (adjust w β) u = pair w u + β*u 0 := by
  simp [adjust,pair,Fin.sum_univ_succ]
  ring

theorem adjust_cast (w : Fin 3 → ℚ) (β : ℚ) :
    (fun i => ((adjust w β i:ℚ):ℝ)) = adjust (fun i => (w i:ℝ)) (β:ℝ) := by
  funext i
  fin_cases i <;> simp [adjust]

theorem compute_eq (d : Read) (w : Fin 8 → ℚ) (β : ℚ) (j : Fin 3 → ℕ) :
    q.compute d w β j = pair w (q.fast d j) + β*q.numerical j 0 := by
  rw [compute,skip_eq,weights,adjust_spec]
  have e : q.fast d j - q.evaluate d 0 =
      Window.changes q.R q.M q.x (q.numerical j 0) (q.numerical j 1) (q.numerical j 2) := by
    simp only [fast,evaluate,Window.values_difference,Pi.zero_apply,sub_zero]
  have a := congrArg (pair w) e
  rw [← pair_sub,adjoint _ _ _ _ (q.numerical j)] at a
  rw [← a]
  ring

def target (d : Read) (w : Fin 8 → ℚ) (β : ℚ) :=
  pair (fun i => (w i:ℝ)) (Window.ledger q.R q.M q.Y q.Z q.b q.a q.x (observed d)) +
    (β:ℝ)*q.exactVector 0

theorem error_eq (d : Read) (w : Fin 8 → ℚ) (β : ℚ) (j : Fin 3 → ℕ) :
    q.target d w β - (q.compute d w β j:ℝ) =
      pair (fun i => (q.weights w β i:ℝ)) (q.residuals (q.numerical j)) := by
  rw [target,compute_eq,Rat.cast_add,Rat.cast_mul,pair_cast,add_sub_add_comm,
    pair_sub,fast,q.difference,adjoint _ _ _ _ (q.residuals (q.numerical j)),
    weights,adjust_cast,back_cast,adjust_spec,← mul_sub]
  rfl

theorem error_spec (d : Read) (w : Fin 8 → ℚ) (β : ℚ) (j : Fin 3 → ℕ) :
    |q.target d w β - (q.compute d w β j:ℝ)| ≤ (q.error w β j:ℝ) := by
  rw [q.error_eq,error,box_cast]
  exact support _ (q.evaluated j)

end Trial

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Dual Quadrature.Numeric

namespace Trial
variable (q : Trial)

def beta := q.x*(q.x^2-1)/(q.x^2+2) * Window.exposure q.R (q.M-q.x)

def net (d : Read) (j : Fin 3 → ℕ) := q.compute d 1 0 j
def outward (d : Read) (j : Fin 3 → ℕ) := q.compute d 1 q.beta j - d 2
def workQ (d : Read) (j : Fin 3 → ℕ) := q.compute d 0 q.beta j

theorem work_cast : (q.beta:ℝ)*q.exactVector 0 =
    Heating.work q.x * Window.surface q.R q.M q.Y q.Z q.x := by
  simp [beta,exposure_cast,exactVector,Heating.work,Window.surface,mul_assoc]

theorem target_total (d : Read) (β : ℚ) :
    q.target d 1 β =
      (∑ i, Window.ledger q.R q.M q.Y q.Z q.b q.a q.x (observed d) i) +
        (β:ℝ)*q.exactVector 0 := by simp [target,pair]

theorem net_eq (d : Read) (j : Fin 3 → ℕ) : q.net d j = ∑ i, q.fast d j i := by
  simp [net,compute_eq,pair]

theorem weights_total (β : ℚ) : q.weights 1 β =
    ![multiplier q.R q.M q.x + mixed q.R q.x + β, high q.R q.x,0] := by
  simp [weights,whole,adjust]

theorem price_total (β : ℚ) (j : Fin 3 → ℕ) :
    q.error 1 β j = |multiplier q.R q.M q.x + mixed q.R q.x + β| * q.radii j 0 +
      |high q.R q.x| * q.radii j 1 := by
  simp [error,weights_total,boxCost,Fin.sum_univ_succ]

theorem total_saving (j : Fin 3 → ℕ) :
    q.error 1 0 j + 2*|temporal q.R| * unit (j 2) ≤ q.summed j := by
  rw [q.price_total,q.summed_eq,cost_formula]
  simp [radii,active]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (q.radii_nonneg j 0)

theorem zero_total {β : ℚ} {j : Fin 3 → ℕ} (hy : q.Y = 0) (hz : q.Z = 0) :
    q.error 1 β j = 0 := by simp [price_total,radii,active,transverse,hy,hz]

theorem work_price (j : Fin 3 → ℕ) :
    q.error 0 q.beta j = |q.beta| * q.radii j 0 := by
  simp [error,weights,Dual.formula,adjust,boxCost,Fin.sum_univ_succ]

end Trial

namespace Regular

variable {q : Trial} (h : Regular q (Window.test q.R))
variable {δ : ℝ} {p : Active.Mixed}
  (hp : Onset.Closed (wave q.x) q.M q.Y q.Z q.b q.a δ p)
include h

theorem materialize (d : Read) :
    q.trialField.eight (Window.test q.R) (observed d) =
      Window.ledger q.R q.M q.Y q.Z q.b q.a q.x (observed d) :=
  Window.canonical _ _ _ h.radius (Rat.cast_nonneg.mpr h.left)
    (Rat.cast_nonneg.mpr h.right) h.above _

include hp

theorem ledger (d : Read) :
    p.eight (Window.test q.R) (observed d) =
      Window.ledger q.R q.M q.Y q.Z q.b q.a q.x (observed d) :=
  Window.closed _ _ _ h.radius (Rat.cast_nonneg.mpr h.left)
    (Rat.cast_nonneg.mpr h.right) h.above _ hp

theorem functional (d : Read) (w : Fin 8 → ℚ) (j : Fin 3 → ℕ) :
    |pair (fun i => (w i:ℝ)) (p.eight (Window.test q.R) (observed d)) -
      ((pair w (q.fast d j):ℚ):ℝ)| ≤ (q.supportCost j w:ℝ) := by
  rw [h.ledger hp]
  exact q.weighted d j w

theorem total (d : Read) (j : Fin 3 → ℕ) :
    |(∑ i, p.eight (Window.test q.R) (observed d) i) - (q.net d j:ℝ)| ≤
      (q.error 1 0 j:ℝ) := by
  rw [h.ledger hp]
  simpa [Trial.target_total,Trial.net] using q.error_spec d 1 0 j

theorem net_exact (d : Read) (j : Fin 3 → ℕ) (hy : q.Y = 0) (hz : q.Z = 0) :
    (∑ i, p.eight (Window.test q.R) (observed d) i) = (q.net d j:ℝ) := by
  have a := h.total hp d j
  rwa [q.zero_total hy hz,Rat.cast_zero,abs_nonpos_iff,sub_eq_zero] at a

theorem work (d : Read) (j : Fin 3 → ℕ) :
    |p.reversible (Window.test q.R) - (q.workQ d j:ℝ)| ≤ (q.error 0 q.beta j:ℝ) := by
  have a := Window.closed_work _ _ _ h.radius (Rat.cast_nonneg.mpr h.left)
    (Rat.cast_nonneg.mpr h.right) h.above hp
  rw [a,← q.work_cast]
  simpa [Trial.target,pair,Trial.workQ] using q.error_spec d 0 q.beta j

theorem outward (d : Read) (j : Fin 3 → ℕ) :
    |p.outflow (Window.test q.R) - (q.outward d j:ℝ)| ≤ (q.error 1 q.beta j:ℝ) := by
  have a := Window.closed_outflow _ _ _ h.radius (Rat.cast_nonneg.mpr h.left)
    (Rat.cast_nonneg.mpr h.right) h.above (observed d) hp
  rw [a,← q.work_cast,Trial.outward,Rat.cast_sub]
  refine le_trans (le_of_eq ?_) (q.error_spec d 1 q.beta j)
  rw [Trial.target_total,show (observed d).stopped = (d 2:ℝ) from rfl]
  congr 1
  ring

theorem outward_exact (d : Read) (j : Fin 3 → ℕ) (hy : q.Y = 0) (hz : q.Z = 0) :
    p.outflow (Window.test q.R) = (q.outward d j:ℝ) := by
  have a := h.outward hp d j
  rwa [q.zero_total hy hz,Rat.cast_zero,abs_nonpos_iff,sub_eq_zero] at a

end Regular

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

namespace Gram
open Window

theorem physical_moments {r : ℚ} (hr : 0 < r) (k l : ℚ) (i j z : ℕ) :
    (16*r/15)^2 ≤ lower r k l i ∧ 16*r/15 ≤ timeMoment r z ∧
    lower r k l i ^ 2 ≤ (16*r/15)^2 * upper r (2*k) (2*l) j := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have a := lower_enclosure hr k l i
  have b := (upper_enclosure r (2*k) (2*l) j).1
  push_cast at b
  refine ⟨by exact_mod_cast a.1,?_,?_⟩
  · rw [timeMoment,if_pos hr]
    exact le_max_left _ _
  have h := (pow_le_pow_left₀ ((sq_nonneg _).trans a.1) a.2.1 2).trans
    ((psd hr' k l).trans (mul_le_mul_of_nonneg_left b (sq_nonneg _)))
  exact_mod_cast h

theorem drag_floor {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {W u v : K} (hw : 0 < W) (hu : u^2 ≤ W^2*v) (x q : K) :
    88/5*x^2*W^2 ≤ transverseValue W x q u v := by
  apply le_of_mul_le_mul_left _ (show 0 < 5*W^2 by positivity)
  have h := mul_nonneg (show 0 ≤ 50*q^2 by positivity) (sub_nonneg.mpr hu)
  unfold transverseValue
  linarith only [h,sq_nonneg (5*q*u-4*x*W^2)]

def signs {K : Type*} [Zero K] [LT K] [LE K] (w : Fin 8 → K) :=
  0 < w 0 ∧ 0 < w 1 ∧ 0 < w 2 ∧ 0 ≤ w 3 ∧ 0 < w 4

theorem values_positive {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {R M x u v t : K} (hr : 0 < R) (hx : 1 < x) (hs : 0 < exposure R (M-x))
    (hu : (16*R/15)^2 ≤ u) (ht : 16*R/15 ≤ t) (hv : u^2 ≤ (16*R/15)^2*v)
    (b a s h p : K) : signs (values R M b a x u v t s h p) := by
  have hw : 0 < 16*R/15 := by positivity
  have hu' := lt_of_lt_of_le (pow_pos hw 2) hu
  have ht' := hw.trans_le ht
  have hp : 0 < x^2-1 := sub_pos.mpr (one_lt_pow₀ hx (by decide))
  have hx' := zero_lt_one.trans hx
  have hd (c : Bool) := lt_of_lt_of_le (by positivity)
    (drag_floor hw hv x (speed x c))
  have hy := hd true
  have hz := hd false
  have ha : 0 < area R (M-x) := mul_pos hs (pow_pos hw _)
  simp [signs,values]
  repeat' constructor
  all_goals positivity

end Gram

namespace Trial
open Window
variable (q : Trial)

theorem center_positive (hr : 0 < q.R) (hx : 1 < q.x) (d : Read) (j : Fin 3 → ℕ) :
    Gram.signs (q.fast d j) := by
  have a := Gram.physical_moments hr (q.waveNumber 0) (q.waveNumber 1) (j 0) (j 1) (j 2)
  have h : 0 < exposure q.R (q.M-q.x) := by
    have g := Dual.trace_positive (Rat.cast_pos.mpr hr) ((q.M-q.x:ℚ):ℝ)
    rw [← Dual.exposure_cast] at g
    exact_mod_cast g
  exact Gram.values_positive hr hx h a.1 a.2.1 a.2.2 _ _ _ _ _

theorem exact_positive (hr : 0 < q.R) (hx : 1 < q.x) (d : Read) :
    Gram.signs (Window.ledger q.R q.M q.Y q.Z q.b q.a q.x (observed d)) := by
  have p : (0:ℝ) < q.R := by exact_mod_cast hr
  have h : (1:ℝ) < q.x := by exact_mod_cast hx
  have z := Gram.minimum p (-(q.Z:ℝ)/q.x)
  have y := Gram.minimum p ((q.Y:ℝ)/q.x)
  have hl := mul_le_mul z y (by positivity) (moment_nonnegative p _)
  rw [← sq] at hl
  exact Gram.values_positive p h (Dual.trace_positive p _) hl (Gram.minimum p _)
    (Gram.psd p _ _) _ _ _ _ _

end Trial
end Kasumi.Drive.Measurement

end

#print axioms Kasumi.Drive.Measurement.Trial.active_nonneg
#print axioms Kasumi.Drive.Measurement.Trial.radii_nonneg
#print axioms Kasumi.Drive.Measurement.Trial.evaluated
#print axioms Kasumi.Drive.Measurement.Trial.difference
#print axioms Kasumi.Drive.Measurement.Trial.individual
#print axioms Kasumi.Drive.Measurement.Trial.weighted
#print axioms Kasumi.Drive.Measurement.Dual.cost_formula
#print axioms Kasumi.Drive.Measurement.Dual.magnitude_corner
#print axioms Kasumi.Drive.Measurement.Dual.upper
#print axioms Kasumi.Drive.Measurement.Dual.joint_corner
#print axioms Kasumi.Drive.Measurement.Dual.least
#print axioms Kasumi.Drive.Measurement.Dual.hom
#print axioms Kasumi.Drive.Measurement.Dual.sum_tighter
#print axioms Kasumi.Drive.Measurement.Trial.summed_eq
#print axioms Kasumi.Drive.Measurement.Trial.summed_cast
#print axioms Kasumi.Drive.Measurement.Trial.optimal
#print axioms Kasumi.Drive.Measurement.Trial.price_nonneg
#print axioms Kasumi.Drive.Measurement.Trial.uniform
#print axioms Kasumi.Drive.Measurement.Trial.uniform_iff
#print axioms Kasumi.Drive.Measurement.Trial.uniform_spec
#print axioms Kasumi.Drive.Measurement.Trial.loss_nonneg
#print axioms Kasumi.Drive.Measurement.Trial.sum_bound
#print axioms Kasumi.Drive.Measurement.Trial.component_eq
#print axioms Kasumi.Drive.Measurement.Trial.skip_eq
#print axioms Kasumi.Drive.Measurement.Trial.adjust_spec
#print axioms Kasumi.Drive.Measurement.Trial.adjust_cast
#print axioms Kasumi.Drive.Measurement.Trial.compute_eq
#print axioms Kasumi.Drive.Measurement.Trial.error_eq
#print axioms Kasumi.Drive.Measurement.Trial.error_spec
#print axioms Kasumi.Drive.Measurement.Trial.work_cast
#print axioms Kasumi.Drive.Measurement.Trial.target_total
#print axioms Kasumi.Drive.Measurement.Trial.net_eq
#print axioms Kasumi.Drive.Measurement.Trial.weights_total
#print axioms Kasumi.Drive.Measurement.Trial.price_total
#print axioms Kasumi.Drive.Measurement.Trial.total_saving
#print axioms Kasumi.Drive.Measurement.Trial.zero_total
#print axioms Kasumi.Drive.Measurement.Trial.work_price
#print axioms Kasumi.Drive.Measurement.Regular.materialize
#print axioms Kasumi.Drive.Measurement.Regular.ledger
#print axioms Kasumi.Drive.Measurement.Regular.functional
#print axioms Kasumi.Drive.Measurement.Regular.total
#print axioms Kasumi.Drive.Measurement.Regular.net_exact
#print axioms Kasumi.Drive.Measurement.Regular.work
#print axioms Kasumi.Drive.Measurement.Regular.outward
#print axioms Kasumi.Drive.Measurement.Regular.outward_exact
#print axioms Kasumi.Drive.Measurement.Gram.physical_moments
#print axioms Kasumi.Drive.Measurement.Gram.drag_floor
#print axioms Kasumi.Drive.Measurement.Gram.values_positive
#print axioms Kasumi.Drive.Measurement.Trial.center_positive
#print axioms Kasumi.Drive.Measurement.Trial.exact_positive
