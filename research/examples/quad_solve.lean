import quad_fast
import quad_allocate

/-! A rational simultaneous test for the state and the computed heat ledger. -/
noncomputable section

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

namespace Trial

def weight (q : Trial) (j : ℕ) (r : ℚ) (u : Fin 3 → ℕ) (i : Fin 8) :=
  rationalGain q.B q.D q.R q.A (q.x+r) j i * r + q.loss u i

def combinedPrice (q : Trial) (j : ℕ) (r : ℚ) (u : Fin 3 → ℕ) :=
  r + ∑ i, q.weight j r u i

def Errors (q : Trial) (d : Read) (x : ℝ) (p : Active.Mixed) (u : Fin 3 → ℕ) :=
  |x-q.x| + ∑ i, |p.eight (Window.test q.R) (observed d) i - (q.fast d u i:ℝ)|

theorem half {τ : ℚ} (ht : 0 < τ) : 0 < τ/2 := by positivity

end Trial

namespace Regular

variable {q : Trial} (h : Regular q (Window.test q.R))
variable {x δ : ℝ} {p : Active.Mixed} {n j : ℕ} {S r τ : ℚ} {W : Set X}
include h

theorem individual (d : Read) (u : Fin 3 → ℕ) (i : Fin 8) :
    |q.trialField.eight (Window.test q.R) (observed d) i - (q.fast d u i:ℝ)| ≤
      (q.loss u i:ℝ) := by rw [h.materialize]; exact q.individual d u i

theorem sum_bound (d : Read) (u : Fin 3 → ℕ) :
    (∑ i, |q.trialField.eight (Window.test q.R) (observed d) i - (q.fast d u i:ℝ)|) ≤
      (q.summed u:ℝ) := by rw [h.materialize]; exact q.sum_bound d u

theorem adequate
    (f : Wave.Result q.B q.D q.R q.A S q.x r q.M q.Y q.Z q.b q.a x δ
      (Window.test q.R) W p j) (d : Read) (u : Fin 3 → ℕ) (e : Readouts) (i : Fin 8) :
    |p.eight (Window.test q.R) e i - (q.fast d u i:ℝ)| ≤
      (q.weight j r u i:ℝ) + |reading e i - reading (observed d) i| := by
  refine (f.heat e (observed d) i _ _ (h.individual d u i)).trans_eq ?_
  rw [Trial.weight,Rat.cast_add,add_right_comm]

theorem combined
    (f : Wave.Result q.B q.D q.R q.A S q.x r q.M q.Y q.Z q.b q.a x δ
      (Window.test q.R) W p j) (d : Read) (u : Fin 3 → ℕ) :
    q.Errors d x p u ≤ (q.combinedPrice j r u:ℝ) := by
  rw [Trial.combinedPrice,Rat.cast_add,Rat.cast_sum]
  refine add_le_add f.estimate (Finset.sum_le_sum fun i _ => ?_)
  simpa using h.adequate f d u (observed d) i

theorem split {η : ℚ} (d : Read) (u : Fin 3 → ℕ)
    (hτ : Wave.ThermalGoal (Window.test q.R) η x q.x p q.trialField) :
    q.Errors d x p u < ((η + q.summed u:ℚ):ℝ) := by
  have hp := hτ (observed d)
  rw [Rat.cast_add]
  refine lt_of_le_of_lt ?_ (add_lt_add_of_lt_of_le hp (h.sum_bound d u))
  rw [add_assoc,← Finset.sum_add_distrib]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => abs_sub_le _ _ _)

theorem complete {η : ℚ} (u : Fin 3 → ℕ)
    (hτ : Wave.ThermalGoal (Window.test q.R) η x q.x p q.trialField)
    (hu : q.summed u ≤ τ-η) (d : Read) : q.Errors d x p u < (τ:ℝ) :=
  (h.split d u hτ).trans_le (Rat.cast_le.mpr (by linarith))

end Regular

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

/-- Realized physical data. The planar relative Mach strength is a separate
unknown. The three readouts can be supplied at the end. -/
structure Scene where
  M : ℚ
  Y : ℚ
  Z : ℚ
  b : ℚ
  a : ℚ
  R : ℚ
  deriving Repr

namespace Scene

variable (f : Scene)

def place (x : ℚ) := Trial.window f.M f.Y f.Z f.b f.a x f.R
def A := (|f.Z|+|f.Y|)*f.R
def D := 32/(5*f.R)
def scale (u : ℚ) := max (max f.R (max f.M (max f.b f.a))) u

def region := closedBall (0:X) (f.R:ℝ) ∩ {p : X | 0 ≤ p 0}

def Physical := 0 ≤ f.M ∧ 0 ≤ f.b ∧ 0 ≤ f.a ∧ 0 < f.R

def exact (x : ℝ) := Drive.field f.M f.Y f.Z f.b f.a x

def compatible (k d ε : ℚ) (x δ : ℝ) (p : Active.Mixed) :=
  1 < x ∧ Onset.Closed (wave x) f.M f.Y f.Z f.b f.a δ p ∧ |signal k p-d| ≤ ε

def inverse (k d τ : ℚ) (n j : ℕ) :=
  Wave.center n j 1 f.D f.R f.A (f.scale (2+d)) k d (τ/2)

def radius (k d τ : ℚ) (n j : ℕ) :=
  Wave.radius n j 1 f.D f.R f.A (f.scale (2+d)) k d (τ/2)

def admitted (k d : ℚ) (x : ℝ) (p : Active.Mixed) :=
  Observed f.M f.Y f.Z f.b f.a k d x p

theorem enclosure (u : ℚ) : u ≤ f.scale u := le_max_right _ _

theorem bounded : IsCompact f.region :=
  (isCompact_closedBall (0:X) _).inter_right (isClosed_le continuous_const (continuous_apply _))

namespace Physical
variable {f : Scene} (h : Physical f) {c ε k d τ x₀ : ℚ} {x δ : ℝ} {p : Active.Mixed}
include h

theorem regular (hc : 1 < c) : Regular (f.place c) (Window.test f.R) :=
  Trial.window_spec _ _ _ h.2.1 h.2.2.1 hc h.2.2.2

theorem domain : Wave.Settings 1 f.D f.R f.A f.M f.Y f.Z f.b f.a
    (Window.test f.R) f.region := by
  have z := h.regular (c:=2) (by norm_num)
  refine ⟨Rat.cast_nonneg.mpr h.1,Rat.cast_nonneg.mpr h.2.1,
    Rat.cast_nonneg.mpr h.2.2.1,h.2.2.2.le,?_,f.bounded,fun _ g => g.2,
    fun _ g => g.1,z.test,z.support⟩
  simp [A]

theorem cover (u : ℚ) : Wave.Scale f.R (f.scale u) f.M f.b f.a := by
  have z := h.domain
  refine ⟨?_,?_,?_,?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · rw [abs_of_nonneg z.lab]
    exact Rat.cast_le.mpr ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_left _ _)))
  · exact Rat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_left _ _))))
  · exact Rat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_left _ _))))

theorem residual (hk : 0 ≤ k) (hc : 1 < c) (j : ℕ) (hp : f.compatible k d ε x δ p) :
    let r := residualRadius k d ε c
    Wave.Result 1 f.D f.R f.A (f.scale (c+r)) c r f.M f.Y f.Z f.b f.a x δ
      (Window.test f.R) f.region p j :=
  h.domain.residual (h.cover _) hk hc (f.enclosure _) hp.1 hp.2.1 hp.2.2 j

theorem inverse_spec (hk : 0 ≤ k) (hd : 1/2 < d) (ht : 0 < τ) {n : ℕ}
    (hn : 0 < n) (j : ℕ) :
    let c := f.inverse k d τ n j
    let r := f.radius k d τ n j
    let q := f.place c
    1 < c ∧ 0 < r ∧ 1 < c-r ∧
    f.admitted k d (recover k d) (f.exact (recover k d)) ∧
    Family f.M f.Y f.Z f.b f.a c q.trialField ∧
    ∀ x p, f.admitted k d x p →
      x = recover k d ∧ Onset.SameFuture (f.exact (recover k d)) p ∧
      Wave.Result 1 f.D f.R f.A (f.scale (2+d)) c r f.M f.Y f.Z f.b f.a x (1/8)
        (Window.test f.R) f.region p j ∧
      Wave.ThermalGoal (Window.test f.R) ((τ/2:ℚ):ℝ) x c p q.trialField ∧
      Wave.AccuracyGoal f.region n f.M c r ((τ/2:ℚ):ℝ) p q.trialField := by
  intro c r q
  obtain ⟨e,g,u,v,z⟩ := h.domain.finite (h.cover _) (f.enclosure _) hn j hk hd (Trial.half ht)
  have a : 0 < r := u
  have b : 1 < c-r := v
  exact ⟨by linarith,a,b,e,g,z⟩

end Physical
end Scene

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

namespace Scene

variable (f : Scene)

/-- Exact rational tests for the forward field, including every spatial time slice. -/
def Check (c r S τ : ℚ) (n : ℕ) : Prop :=
  let L := Wave.modulus S f.A
  let J := Wave.jump S f.A c
  L*r ≤ τ ∧ Wave.whole n f.M c r L J f.R ≤ τ^n ∧
    Wave.eachSlice n f.M c r L J f.R ≤ τ^n

instance check_decidable (c r S τ : ℚ) (n : ℕ) : Decidable (f.Check c r S τ n) := by
  unfold Check
  infer_instance

def fieldPass (c r S τ : ℚ) (n : ℕ) : Bool := decide (f.Check c r S τ n)

theorem on_field {c r S τ : ℚ} {n j : ℕ} {x δ : ℝ} {p : Active.Mixed}
    (h : Wave.Result 1 f.D f.R f.A S c r f.M f.Y f.Z f.b f.a x δ
      (Window.test f.R) f.region p j) (hn : 0 < n) (ht : 0 < τ)
    (z : f.fieldPass c r S τ n = true) (hd : δ = 1/8) :
    Wave.AccuracyGoal f.region n f.M c r τ p (f.place c).trialField := by
  have a := h.state hd
  obtain ⟨l,v,w⟩ := of_decide_eq_true z
  have t := Rat.cast_nonneg (K:=ℝ) |>.mpr ht.le
  have m := Rat.cast_le (K:=ℝ) |>.mpr l
  have b := Rat.cast_le (K:=ℝ) |>.mpr v
  have s := Rat.cast_le (K:=ℝ) |>.mpr w
  rw [Rat.cast_mul] at m
  rw [Wave.cast_whole,Rat.cast_pow] at b
  rw [Wave.cast_each,Rat.cast_pow] at s
  exact ⟨Wave.meets hn t a.integrated m b,fun y => Wave.meets hn t (a.each y) m s⟩

def margin (c r τ : ℚ) (j : ℕ) :=
  τ - (r + ∑ i : Fin 8, rationalGain 1 f.D f.R f.A (c+r) j i * r)

theorem remaining (c r τ : ℚ) (j : ℕ) (u : Fin 3 → ℕ) :
    (f.place c).combinedPrice j r u < τ ↔ (f.place c).summed u < f.margin c r τ j := by
  rw [Trial.combinedPrice,Trial.summed,margin,lt_sub_iff_add_lt]
  unfold Trial.weight
  rw [Finset.sum_add_distrib,← add_assoc,add_comm]
  rfl

def tolerance (k d ε c τ : ℚ) (j : ℕ) := f.margin c (residualRadius k d ε c) τ j

def passes (k d ε c τ : ℚ) (n j : ℕ) : Bool :=
  let r := residualRadius k d ε c
  f.fieldPass c r (f.scale (c+r)) τ n && decide (0 < f.tolerance k d ε c τ j)

def Achieved (c r τ : ℚ) (n : ℕ) (u : Fin 3 → ℕ) (x δ : ℝ) (p : Active.Mixed) :=
  (∀ d, (f.place c).Errors d x p u < (τ:ℝ)) ∧
    (δ = 1/8 → Wave.AccuracyGoal f.region n f.M c r τ p (f.place c).trialField)


namespace Physical
variable {f : Scene} (h : Physical f) {c ε k d τ : ℚ} {x δ : ℝ} {p : Active.Mixed}
include h

theorem from_signal {n : ℕ} (j : ℕ) (hn : 0 < n) (ht : 0 < τ) (hk : 0 ≤ k) (hc : 1 < c)
    (hp : f.compatible k d ε x δ p) (z : f.passes k d ε c τ n j = true)
    {u : Fin 3 → ℕ} (hu : (f.place c).summed u < f.tolerance k d ε c τ j) :
    f.Achieved c (residualRadius k d ε c) τ n u x δ p := by
  have a := h.residual hk hc j hp
  have y := (f.remaining c _ τ j u).mpr hu
  exact ⟨fun e => ((h.regular hc).combined a e u).trans_lt (Rat.cast_lt.mpr y),
    f.on_field a hn ht (Bool.and_eq_true _ _ |>.mp z).1⟩

theorem solve {n : ℕ} (j : ℕ) (hn : 0 < n) (ht : 0 < τ) (hk : 0 ≤ k) (hd : 1/2 < d)
    (hp : f.compatible k d 0 x δ p) {u : Fin 3 → ℕ}
    (hu : (f.place (f.inverse k d τ n j)).summed u ≤ τ/2) :
    let c := f.inverse k d τ n j
    let r := f.radius k d τ n j
    (∀ e, (f.place c).Errors e x p u < (τ:ℝ)) ∧
    (δ = 1/8 → Wave.AccuracyGoal f.region n f.M c r ((τ/2:ℚ):ℝ) p (f.place c).trialField) := by
  intro c r
  have hc : 1 < c := (h.inverse_spec hk hd ht hn j).1
  have hs := hp.2.2
  rw [Rat.cast_zero,abs_nonpos_iff,sub_eq_zero] at hs
  have a := h.domain.prescribed (h.cover _) (f.enclosure _) hn j hk hd
    (Trial.half ht) hp.1 hp.2.1 hs
  exact ⟨(h.regular hc).complete u a.2.1 (by
    rw [show τ - τ/2 = τ/2 by ring]
    exact hu),a.2.2⟩

end Physical
end Scene

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Dual

namespace Trial

variable (q : Trial)

def factors : Fin 3 → ℚ :=
  ![(|multiplier q.R q.M q.x|+|mixed q.R q.x|)*q.active 0,
    |high q.R q.x| * q.active 1,2*|temporal q.R| * q.active 2]

theorem factors_nonneg (i : Fin 3) : 0 ≤ q.factors i := by
  have h := q.active_nonneg i
  fin_cases i <;> simp [factors] at * <;> exact mul_nonneg (by positivity) h

def allocate (τ : ℚ) := Allocation.choose q.factors τ

theorem cost_eq (j : Fin 3 → ℕ) :
    q.summed j = Allocation.cost q.factors j := by
  rw [q.summed_eq,cost_formula]
  simp [Allocation.cost,Fin.sum_univ_succ,factors,radii,unit,div_eq_mul_inv,mul_assoc,add_assoc]

theorem feasible {τ : ℚ} (ht : 0 < τ) : q.summed (q.allocate τ) < τ := by
  rw [cost_eq]
  exact Allocation.choose_lt q.factors_nonneg ht

theorem minimal {τ : ℚ} (ht : 0 < τ) {j : Fin 3 → ℕ} (hj : q.summed j < τ) :
    (∑ i, q.allocate τ i) ≤ ∑ i, j i := by
  rw [cost_eq] at hj
  exact Allocation.choose_min q.factors_nonneg ht hj

theorem against_uniform {τ : ℚ} (ht : 0 < τ) :
    (∑ i, q.allocate τ i) ≤ 3 * q.bits τ := by
  simpa using q.minimal ht (q.uniform_spec ht)

def functionalWeights (w : Fin 8 → ℚ) (β : ℚ) (i : Fin 3) :=
  |q.weights w β i| * q.active i

def allocateFor (w : Fin 8 → ℚ) (β τ : ℚ) := Allocation.choose (q.functionalWeights w β) τ

theorem goal_weights (w : Fin 8 → ℚ) (β : ℚ) (i : Fin 3) :
    0 ≤ q.functionalWeights w β i := mul_nonneg (abs_nonneg _) (q.active_nonneg i)

theorem goal_cost (w : Fin 8 → ℚ) (β : ℚ) (j : Fin 3 → ℕ) :
    q.error w β j = Allocation.cost (q.functionalWeights w β) j := by
  simp [error,boxCost,Allocation.cost,functionalWeights,radii,unit,div_eq_mul_inv,mul_assoc]

theorem goal_choice (w : Fin 8 → ℚ) (β : ℚ) {τ : ℚ} (ht : 0 < τ) :
    let j := q.allocateFor w β τ
    q.error w β j < τ ∧ ∀ v, q.error w β v < τ → (∑ i, j i) ≤ ∑ i, v i := by
  intro j
  simp only [goal_cost]
  have a := Allocation.choose_spec (q.goal_weights w β) ht
  exact ⟨a.1,a.2.1⟩

end Trial

end Kasumi.Drive.Measurement

end

#print axioms Kasumi.Drive.Measurement.Trial.half
#print axioms Kasumi.Drive.Measurement.Regular.individual
#print axioms Kasumi.Drive.Measurement.Regular.sum_bound
#print axioms Kasumi.Drive.Measurement.Regular.adequate
#print axioms Kasumi.Drive.Measurement.Regular.combined
#print axioms Kasumi.Drive.Measurement.Regular.split
#print axioms Kasumi.Drive.Measurement.Regular.complete
#print axioms Kasumi.Drive.Measurement.Scene.enclosure
#print axioms Kasumi.Drive.Measurement.Scene.bounded
#print axioms Kasumi.Drive.Measurement.Scene.Physical.regular
#print axioms Kasumi.Drive.Measurement.Scene.Physical.domain
#print axioms Kasumi.Drive.Measurement.Scene.Physical.cover
#print axioms Kasumi.Drive.Measurement.Scene.Physical.residual
#print axioms Kasumi.Drive.Measurement.Scene.Physical.inverse_spec
#print axioms Kasumi.Drive.Measurement.Scene.on_field
#print axioms Kasumi.Drive.Measurement.Scene.remaining
#print axioms Kasumi.Drive.Measurement.Scene.Physical.from_signal
#print axioms Kasumi.Drive.Measurement.Scene.Physical.solve
#print axioms Kasumi.Drive.Measurement.Trial.factors_nonneg
#print axioms Kasumi.Drive.Measurement.Trial.cost_eq
#print axioms Kasumi.Drive.Measurement.Trial.feasible
#print axioms Kasumi.Drive.Measurement.Trial.minimal
#print axioms Kasumi.Drive.Measurement.Trial.against_uniform
#print axioms Kasumi.Drive.Measurement.Trial.goal_weights
#print axioms Kasumi.Drive.Measurement.Trial.goal_cost
#print axioms Kasumi.Drive.Measurement.Trial.goal_choice
