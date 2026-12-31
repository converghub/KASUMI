import quad_sensitivity

/-! From cut-point data to one observation, eight values and a joint error budget. -/
noncomputable section

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Bound Budget

abbrev Nodes (n : ℕ) := Fin n → ℚ
abbrev Channel (n : ℕ) := Nodes n → ℚ

def Precision {n : ℕ} (R : ℚ) (N : ℕ) (f : Space n → ℝ) (v : Channel n) (e : ℚ) : Prop :=
  ∀ j : Tile n N, |f (toSpace (centerQ R j)) - (v (centerQ R j):ℝ)| ≤ (e:ℝ)

def Contrast (R : ℚ) (N : ℕ) (v : Bool → Channel 4) (J : ℚ) : Prop :=
  0 ≤ J ∧ ∀ j : Tile 4 N, |v false (centerQ R j) - v true (centerQ R j)| ≤ J

structure Samples where
  shock : Channel 3
  drag : Bool → Channel 4
  gate : Channel 4
  slip : Channel 3
  temp : Bool → Channel 4

structure Limit where
  e : Fin 5 → ℚ
  drag : ℚ
  temp : ℚ

variable {R e J : ℚ} {N n : ℕ} {q : Trial} {φ : Scalar}
  {v : Samples} {k : Limit} {u : Budget}

structure Valid (q : Trial) (φ : Scalar) (N : ℕ) (v : Samples) (k : Limit) : Prop where
  shock : Precision q.R N (q.shock φ) v.shock (k.e 0)
  drag : ∀ c, Precision q.R N (q.drag φ c) (v.drag c) (k.e 1)
  gate : Precision q.R N φ v.gate (k.e 2)
  slip : Precision q.R N (q.slip φ) v.slip (k.e 3)
  temp : ∀ c, Precision q.R N (q.temp φ c) (v.temp c) (k.e 4)
  loads : Contrast q.R N v.drag k.drag
  pressures : Contrast q.R N v.temp k.temp

namespace Trial

variable (p : Trial)

def position (y : Nodes 3) := p.s*y 0

def integrate (N : ℕ) (u : Bool → Channel 4) :=
  Quadrature.Graph.cutEstimateQ (n:=3) cut p.R N p.position (u false) (u true)

def withFront (N : ℕ) (L e J : ℚ) :=
  Quadrature.Graph.cutBoundQ 3 N p.R L e |p.s| 0 J

def rule (N : ℕ) (w : Samples) : Fin 5 → ℚ :=
  ![estimateQ p.R N w.shock,p.integrate N w.drag,estimateQ p.R N w.gate,
    estimateQ p.R N w.slip,p.integrate N w.temp]

def costs (N : ℕ) (k : Limit) : Fin 5 → ℚ :=
  ![sharpBoundQ 3 N p.R (p.gradient 0) (k.e 0),
    p.withFront N (p.gradient 1) (k.e 1) k.drag,
    sharpBoundQ 4 N p.R (p.gradient 2) (k.e 2),
    sharpBoundQ 3 N p.R (p.gradient 3) (k.e 3),
    p.withFront N (p.gradient 4) (k.e 4) k.temp]

theorem height_cont : Continuous p.hgt := continuous_const.mul (continuous_apply (0 : Axis))

theorem height_lip (a b : Vec) : |p.hgt a - p.hgt b| ≤ ((|p.s| : ℚ):ℝ)*dist a b := by
  unfold hgt height
  rw [← mul_sub,abs_mul,Rat.cast_abs,← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist _ _ _) (abs_nonneg _)

theorem height_match : Precision p.R N p.hgt p.position 0 := by
  intro j
  simp [hgt,height,toSpace,position]

end Trial

theorem cube_bound {f : Space n → ℝ} {a : Channel n}
    (hr : 0 < R) (hn : 0 < N) (h : CompactSlope R f u) (g : Precision R N f a e) :
    |(∫ x, f x)-(estimateQ R N a:ℝ)| ≤ (sharpBoundQ n N R u.slope e:ℝ) :=
  sharp_rational_univ hr hn (h.nonneg hr.le) h.zero h.rate g

theorem cut_bound {f : Bool → Scalar} {a : Bool → Channel 4}
    (hr : 0 < q.R) (hn : 0 < N) (h : ∀ c, CompactSlope q.R (f c) u)
    (g : ∀ c, Precision q.R N (f c) (a c) e) (k : Contrast q.R N a J) :
    |(∫ p, sample q.s f p) - (q.integrate N a:ℝ)| ≤ (q.withFront N u.slope e J:ℝ) := by
  have hz (p : X) (hp : p ∉ closedBall (0:X) (q.R:ℝ)) : sample q.s f p = 0 := by
    unfold sample Quadrature.Graph.piece
    split <;> exact (h _).zero p hp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact Quadrature.Graph.cut_rational hr hn cut q.height_cont.measurable
    ((h false).nonneg hr.le) k.1 k.2 (fun z _ w _ => q.height_lip z w)
    (h false).rate (h true).rate q.height_match (g false) (g true)

theorem five_errors (h : Regular q φ) (hn : 0 < N) (g : Valid q φ N v k) (i : Fin 5) :
    |q.integrals φ i - (q.rule N v i:ℝ)| ≤ (q.costs N k i:ℝ) := by
  rw [q.values]
  fin_cases i
  · exact cube_bound h.size hn h.shock g.shock
  · exact cut_bound (q:=q) h.size hn h.drag g.drag g.loads
  · exact cube_bound h.size hn h.testSlope g.gate
  · exact cube_bound h.size hn h.slip g.slip
  · exact cut_bound (q:=q) h.size hn h.temp g.temp g.pressures

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

abbrev Read := Fin 3 → ℚ

def observed (d : Read) : Readouts := ⟨d 0,d 1,d 2⟩

def coefficients {K : Type*} [Field K] (b a : K) (v : Fin 5 → K) : Fin 8 → K :=
  totals b a 0 0 0 v

theorem totals_cast (b a : ℚ) (d : Read) (v : Fin 5 → ℚ) (i : Fin 8) :
    (totals (K:=ℚ) b a (d 0) (d 1) (d 2) v i:ℝ) =
      totals (b:ℝ) a (observed d).space (observed d).time (observed d).stopped
        (fun j => (v j:ℝ)) i := by
  fin_cases i <;> simp [totals,observed]

theorem coefficients_cast (b a : ℚ) (v : Fin 5 → ℚ) (i : Fin 8) :
    (coefficients (K:=ℚ) b a v i:ℝ) = coefficients (b:ℝ) a (fun j => (v j:ℝ)) i := by
  simpa only [coefficients,observed,Pi.zero_apply,Rat.cast_zero] using
    totals_cast b a 0 v i

theorem propagate (b a : ℝ) {v w e : Fin 5 → ℝ}
    (h : ∀ j, |v j - w j| ≤ e j) (s t m : ℝ) (i : Fin 8) :
    |totals b a s t m v i - totals b a s t m w i| ≤ coefficients b a e i := by
  have mul (f : ℝ) (hf : 0 ≤ f) : |f*v 2 - f*w 2| ≤ f*e 2 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hf]
    exact mul_le_mul_of_nonneg_left (h 2) hf
  fin_cases i
  · exact h 0
  · exact h 1
  · exact mul (2+2*b^2) (by positivity)
  · exact mul (2*b^2+4*a^2) (by positivity)
  · exact h 3
  · simpa [totals,coefficients] using h 4
  · simp [totals,coefficients]
  · simp [totals,coefficients]

namespace Trial
variable (q : Trial)

def eight (N : ℕ) (v : Samples) (d : Read) : Fin 8 → ℚ :=
  totals q.b q.a (d 0) (d 1) (d 2) (q.rule N v)

def budgets (N : ℕ) (k : Limit) := coefficients q.b q.a (q.costs N k)
def total (N : ℕ) (k : Limit) := ∑ i, q.budgets N k i

def trialField := Drive.field q.M q.Y q.Z q.b q.a q.x

def bound (N : ℕ) (k : Limit) (j : ℕ) (r : ℚ) (i : Fin 8) :=
  rationalGain q.B q.D q.R q.A (q.x+r) j i * r + q.budgets N k i

end Trial

variable {q : Trial} {φ : Scalar} {N : ℕ} {v : Samples} {k : Limit}

theorem tested (h : Regular q φ) (hn : 0 < N) (g : Valid q φ N v k) (d : Read) (i : Fin 8) :
    |q.trialField.eight φ (observed d) i - (q.eight N v d i:ℝ)| ≤ (q.budgets N k i:ℝ) := by
  rw [Trial.trialField,h.field,Trial.eight,totals_cast,Trial.budgets,coefficients_cast]
  exact propagate (q.b:ℝ) q.a (five_errors h hn g) _ _ _ i

theorem close_enough (h : Regular q φ) (hn : 0 < N) (g : Valid q φ N v k) (d : Read) :
    ∑ i, |q.trialField.eight φ (observed d) i - (q.eight N v d i:ℝ)| ≤ (q.total N k:ℝ) := by
  rw [Trial.total,Rat.cast_sum]
  exact Finset.sum_le_sum fun i _ => tested h hn g d i

theorem assessed (h : Regular q φ) (hn : 0 < N) (g : Valid q φ N v k)
    {S r : ℚ} {x δ : ℝ} {W : Set X} {p : Active.Mixed} {j : ℕ}
    (f : Wave.Result q.B q.D q.R q.A S q.x r q.M q.Y q.Z q.b q.a x δ φ W p j)
    (e : Readouts) (d : Read) (i : Fin 8) :
    |p.eight φ e i - (q.eight N v d i:ℝ)| ≤
      (q.bound N k j r i:ℝ) + |reading e i - reading (observed d) i| := by
  refine (f.heat e (observed d) i _ _ (tested h hn g d i)).trans_eq ?_
  rw [Trial.bound,Rat.cast_add,add_right_comm]

theorem specified (h : Regular q φ) (hn : 0 < N) (g : Valid q φ N v k)
    {τ : ℚ} {x : ℝ} {p : Active.Mixed} (d : Read)
    (hτ : Wave.ThermalGoal φ τ x q.x p q.trialField) :
    |x-q.x| + ∑ i, |p.eight φ (observed d) i - (q.eight N v d i:ℝ)| < ((τ + q.total N k:ℚ):ℝ) := by
  have hp := hτ (observed d)
  rw [Rat.cast_add]
  refine lt_of_le_of_lt ?_ (add_lt_add_of_lt_of_le hp (close_enough h hn g d))
  rw [add_assoc,← Finset.sum_add_distrib]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => abs_sub_le _ _ _)

end Kasumi.Drive.Measurement

end

#print axioms Kasumi.Drive.Measurement.Trial.height_cont
#print axioms Kasumi.Drive.Measurement.Trial.height_lip
#print axioms Kasumi.Drive.Measurement.Trial.height_match
#print axioms Kasumi.Drive.Measurement.cube_bound
#print axioms Kasumi.Drive.Measurement.cut_bound
#print axioms Kasumi.Drive.Measurement.five_errors
#print axioms Kasumi.Drive.Measurement.totals_cast
#print axioms Kasumi.Drive.Measurement.coefficients_cast
#print axioms Kasumi.Drive.Measurement.propagate
#print axioms Kasumi.Drive.Measurement.tested
#print axioms Kasumi.Drive.Measurement.close_enough
#print axioms Kasumi.Drive.Measurement.assessed
#print axioms Kasumi.Drive.Measurement.specified
