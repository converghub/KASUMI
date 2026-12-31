import quad_moment
import quad_numeric_angle
import quad_window

/-! Rational evaluation on each cell, with an explicit cost for elementary functions. -/
noncomputable section

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Bound Budget Quadrature.Numeric

def trim (R r : ℚ) := max (min r R) (-R)

theorem trim_cast (R r : ℚ) : (trim R r:ℝ) = Quadrature.Graph.clip R r := by
  simp [trim,Quadrature.Graph.clip]

theorem trim_safe {R r : ℚ} {x : ℝ} {j : ℕ} (h : |x| ≤ (R:ℝ))
    (e : |x - (r:ℝ)| ≤ quantum j) :
    Spread (quantum j) x (trim R r) ⟨R,1⟩ := by
  have t := abs_le.mp h
  have b : Quadrature.Graph.clip R x = x := by
    rw [Quadrature.Graph.clip,min_eq_left t.2,max_eq_left t.1]
  rw [trim_cast]
  have a := Quadrature.Graph.clip_abs R x r
  rw [b] at a
  refine ⟨h,Quadrature.Graph.clip_range ((abs_nonneg _).trans h) _,zero_le_one,?_⟩
  simpa only [Rat.cast_one,one_mul] using a.trans e

theorem frozen {x : ℝ} {v b : ℚ} {r : ℝ} (h : |x| ≤ (b:ℝ)) (g : (v:ℝ) = x) :
    Spread r x v ⟨b,0⟩ := by rw [g]; exact Spread.scalar h

/-- The test and its time derivative have exact rational values at the tags.
The envelope proof is kept separate. -/
structure Functions where
  test : Channel 4
  time : Channel 4

structure Matches (φ : Scalar) (g : Functions) : Prop where
  value : ∀ p, (g.test p:ℝ) = φ (toSpace p)
  derivative : ∀ p, (g.time p:ℝ) = dx 0 φ (toSpace p)

def quartic (R : ℚ) : Functions := ⟨Window.testQ R,Window.timeQ R⟩

theorem quartic_matches (R : ℚ) : Matches (Window.test R) (quartic R) :=
  ⟨Window.cast_test R,Window.cast_time R⟩

def touch (s : ℚ) (y : Nodes 3) : Nodes 4 := ![y 0,s*y 0,y 1,y 2]

theorem touch_value (q : Trial) (y : Nodes 3) :
    toSpace (touch q.s y) = face ((q.M:ℝ)-q.x) (toSpace y) := by
  funext i
  fin_cases i <;> simp [toSpace,touch,face,Trial.s]

namespace Trial
variable (q : Trial)

def profile (j : ℕ) (a b : ℚ) := trim q.E (exponential (angular q.Y q.Z q.x a b) j)
def offsetAt (j : ℕ) (t : ℚ) := trim q.F (exponential (-2*t) j)
def angleAt (j : ℕ) (p : Nodes 4) := trim 2 (angle |p 1 - q.s*p 0| j)

def samples (j : ℕ) (g : Functions) : Samples where
  shock y := trialHeat q.x * q.profile j (y 1) (y 2) * g.test (touch q.s y)
  slip y := 2*g.test (touch q.s y)
  gate := g.test
  drag c p := production q.material q.x (q.speed c * q.profile j (p 2) (p 3)) (p 2)
    (q.offsetAt j (p 0)) * g.test p
  temp c p := content q.material (q.gasP c) (p 0) (q.offsetAt j (p 0))
    (q.angleAt j p) * g.time p

end Trial

theorem tag_mem {q : Trial} {N n : ℕ} (hr : 0 < q.R) (hn : 0 < N) (i : Tile n N) :
    toSpace (centerQ q.R i) ∈ closedBall 0 (q.R:ℝ) := by
  rw [Quadrature.center_cast]
  have h := Rat.cast_pos (K:=ℝ) |>.mpr hr
  exact box_in_ball h.le (cell_subset h i (center_mem h hn i))

namespace Regular
open Trial
variable {q : Trial} {φ : Scalar} (h : Regular q φ)
include h

theorem profile_tag {n : ℕ} {p : Nodes n} (hp : toSpace p ∈ closedBall 0 (q.R:ℝ))
    (a b : Fin n) (j : ℕ) :
    Spread (quantum j)
      (Real.exp (angular (q.Y:ℝ) q.Z q.x (toSpace p a) (toSpace p b)))
      (q.profile j (p a) (p b)) ⟨q.E,1⟩ := by
  refine trim_safe (h.profile (Spread.coord hp hp a) (Spread.coord hp hp b)).left ?_
  simpa only [angular,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_neg,toSpace]
    using exponential_spec (angular q.Y q.Z q.x (p a) (p b)) j

omit h

theorem offset_tag {p : Nodes 4} (hp : toSpace p ∈ closedBall 0 (q.R:ℝ)) (j : ℕ) :
    Spread (quantum j) (Slide.drift (toSpace p)) (q.offsetAt j (p 0)) ⟨q.F,1⟩ := by
  refine trim_safe (drift hp hp).left ?_
  simpa only [Slide.drift,Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat,toSpace]
    using exponential_spec (-2*p 0) j

theorem bend_tag {p : Nodes 4} (hp : toSpace p ∈ closedBall 0 (q.R:ℝ)) (j : ℕ) :
    Spread (quantum j) (Real.arctan |toSpace p 1 - (q.s:ℝ)*toSpace p 0|)
      (q.angleAt j p) ⟨2,1⟩ := by
  refine trim_safe (bend hp hp).left ?_
  simpa only [Rat.cast_sub,Rat.cast_abs,Rat.cast_mul,toSpace]
    using angle_spec |p 1-q.s*p 0| j

end Regular

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Bound Budget Quadrature.Numeric

variable {q : Trial} {φ : Scalar} {g : Functions} {N : ℕ}

namespace Regular
variable (h : Regular q φ) (hg : Matches φ g)
include h hg

theorem read_gate (r : ℝ) (p : Nodes 4) :
    Spread r (φ (toSpace p)) (g.test p) ⟨q.B,0⟩ :=
  frozen (h.test.values _) (hg.value p)

theorem read_trace (r : ℝ) (p : Nodes 3) :
    Spread r (φ (face (q.s:ℝ) (toSpace p))) (g.test (touch q.s p)) ⟨q.B,0⟩ := by
  refine frozen (h.test.values _) ?_
  rw [hg.value,touch_value,Trial.s,Rat.cast_sub]

theorem tag_shock {p : Nodes 3} (hp : toSpace p ∈ closedBall 0 (q.R:ℝ)) (j : ℕ) :
    Spread (quantum j) (q.shock φ (toSpace p))
      ((q.samples j g).shock p) (q.heatCap Trial.roundoff) := by
  simp only [Trial.shock,sheetHeat,amplitude,Trial.samples,Rat.cast_mul,heat_cast]
  exact Spread.heat_bound (q:=q) (u:=Trial.roundoff)
    (h.profile_tag hp 1 2 j) (h.read_trace hg _ _)

theorem tag_slip (p : Nodes 3) (j : ℕ) :
    Spread (quantum j) (q.slip φ (toSpace p))
      ((q.samples j g).slip p) (q.slipCap Trial.roundoff) := by
  simp only [Trial.slip,sheetSlip,Trial.samples,Rat.cast_mul,Rat.cast_ofNat]
  exact Spread.slip_bound (q:=q) (u:=Trial.roundoff) (h.read_trace hg _ _)

theorem tag_drag {p : Nodes 4} (hp : toSpace p ∈ closedBall 0 (q.R:ℝ)) (j : ℕ) (c : Bool) :
    Spread (quantum j) (q.drag φ c (toSpace p))
      ((q.samples j g).drag c p) (q.dragCap Trial.roundoff) := by
  simp only [Trial.drag,q.production_eq h.strength,Trial.samples]
  have e := Spread.production_bound (u:=Trial.roundoff) h.strength c
    (h.profile_tag hp 2 3 j) (frozen (r:=quantum j) (Spread.coord hp hp 2).left
      (show (p 2:ℝ) = toSpace p 2 from rfl))
    (offset_tag hp j) (h.read_gate hg _ p)
  refine e.same rfl ?_
  simp [production]

theorem tag_temp {p : Nodes 4} (hp : toSpace p ∈ closedBall 0 (q.R:ℝ)) (j : ℕ) (c : Bool) :
    Spread (quantum j) (q.temp φ c (toSpace p))
      ((q.samples j g).temp c p) (q.energyCap Trial.roundoff) := by
  simp only [Trial.temp,q.content_eq,Trial.samples]
  have e := Spread.content_bound (u:=Trial.roundoff) h.strength c
    (frozen (r:=quantum j) (Spread.coord hp hp 0).left (show (p 0:ℝ) = toSpace p 0 from rfl))
    (offset_tag hp j) (bend_tag hp j) (frozen (derivative h.test 0 _) (hg.derivative p))
  refine e.same rfl ?_
  simp [content]
end Regular

theorem precision_of_spread {R : ℚ} {n : ℕ} {u : Budget} {f : Space n → ℝ} {v : Channel n}
    (hr : 0 < R) (hn : 0 < N) {j : ℕ}
    (g : ∀ p, toSpace p ∈ closedBall 0 (R:ℝ) →
      Spread (quantum j) (f (toSpace p)) (v p) u) :
    Precision R N f v (u.slope * unit j) := by
  intro i
  rw [Rat.cast_mul,unit_cast]
  have t : toSpace (centerQ R i) ∈ closedBall 0 (R:ℝ) := by
    rw [Quadrature.center_cast]
    have h := Rat.cast_pos (K:=ℝ) |>.mpr hr
    exact box_in_ball h.le (cell_subset h i (center_mem h hn i))
  exact (g _ t).delta

theorem contrast_of_spread {n : ℕ} {f : Bool → Scalar} {v : Bool → Channel 4}
    {u : Budget} (hr : 0 < q.R) (hn : 0 < N)
    (g : ∀ p, toSpace p ∈ closedBall 0 (q.R:ℝ) → ∀ c,
      Spread (quantum n) (f c (toSpace p)) (v c p) u) :
    Contrast q.R N v (2*u.value) := by
  have z := (g 0 (by
    rw [show toSpace (0 : Nodes 4) = 0 by ext; simp [toSpace]]
    exact mem_closedBall_self (Rat.cast_nonneg.mpr hr.le)) false).magnitude
  refine ⟨mul_nonneg (by norm_num) (Rat.cast_nonneg.mp z),?_⟩
  intro i
  have m := g _ (tag_mem (q:=q) hr hn i)
  have t := (abs_sub _ _).trans (add_le_add (m false).right (m true).right)
  rw [← two_mul] at t
  exact_mod_cast t

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Bound Budget Quadrature.Numeric

variable {q : Trial} {φ : Scalar} {g : Functions} {N : ℕ}

namespace Trial

def limits (q : Trial) (j : ℕ) : Limit :=
  ⟨fun i => q.sensitivity i * unit j, 2*(q.dragCap roundoff).value, 2*(q.energyCap roundoff).value⟩

/-- Rational plan for a centered compact test, with its proved derivative bounds. -/
def window (M Y Z b a x R : ℚ) : Trial :=
  ⟨M,Y,Z,b,a,x,R,1,32/(5*R),392/(25*R^2)⟩

theorem window_spec (M Y Z : ℚ) {b a x R : ℚ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hx : 1 < x) (hr : 0 < R) :
    Regular (window M Y Z b a x R) (Window.test R) := by
  have hp : 0 < (R:ℝ) := Rat.cast_pos.mpr hr
  refine ⟨hb,ha,hx,hr,?_,Window.supported hp,?_,?_⟩
  · simpa [window] using Window.envelope_small hp
  · change 0 ≤ (392/(25*R^2):ℚ)
    positivity
  · intro p _ z _
    simpa [window] using Window.time_slope_small hp p z

end Trial

namespace Regular
variable (h : Regular q φ) (hg : Matches φ g)

include h hg in
theorem samples_valid (hn : 0 < N) (j : ℕ) :
    Valid q φ N (q.samples j g) (q.limits j) := by
  have eq (p : Nodes 4) (_ : toSpace p ∈ closedBall 0 (q.R:ℝ)) :
      Spread (quantum j) (φ (toSpace p)) (g.test p) ⟨q.B,0⟩ := h.read_gate hg _ _
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact precision_of_spread (u:=q.heatCap Trial.roundoff) h.size hn (fun _ hy => h.tag_shock hg hy j)
  · exact fun c => precision_of_spread (u:=q.dragCap Trial.roundoff) h.size hn
      (fun _ hy => h.tag_drag hg hy j c)
  · exact precision_of_spread h.size hn eq
  · exact precision_of_spread (u:=q.slipCap Trial.roundoff) h.size hn (fun _ _ => h.tag_slip hg _ j)
  · exact fun c => precision_of_spread (u:=q.energyCap Trial.roundoff) h.size hn
      (fun _ hy => h.tag_temp hg hy j c)
  · exact contrast_of_spread (u:=q.dragCap Trial.roundoff) (f:=q.drag φ) (n:=j) (q:=q)
      h.size hn (fun _ hp => h.tag_drag hg hp j)
  · exact contrast_of_spread (u:=q.energyCap Trial.roundoff) (f:=q.temp φ) (n:=j) (q:=q)
      h.size hn (fun _ hp => h.tag_temp hg hp j)

include h hg in
theorem all_values (hn : 0 < N) (j : ℕ) (d : Read) (i : Fin 8) :
    |q.trialField.eight φ (observed d) i - (q.eight N (q.samples j g) d i:ℝ)| ≤
      (q.budgets N (q.limits j) i:ℝ) :=
  tested h hn (h.samples_valid hg hn j) d i

end Regular

end Kasumi.Drive.Measurement

end

#print axioms Kasumi.Drive.Measurement.trim_cast
#print axioms Kasumi.Drive.Measurement.trim_safe
#print axioms Kasumi.Drive.Measurement.frozen
#print axioms Kasumi.Drive.Measurement.quartic_matches
#print axioms Kasumi.Drive.Measurement.touch_value
#print axioms Kasumi.Drive.Measurement.tag_mem
#print axioms Kasumi.Drive.Measurement.Regular.profile_tag
#print axioms Kasumi.Drive.Measurement.Regular.offset_tag
#print axioms Kasumi.Drive.Measurement.Regular.bend_tag
#print axioms Kasumi.Drive.Measurement.Regular.read_gate
#print axioms Kasumi.Drive.Measurement.Regular.read_trace
#print axioms Kasumi.Drive.Measurement.Regular.tag_shock
#print axioms Kasumi.Drive.Measurement.Regular.tag_slip
#print axioms Kasumi.Drive.Measurement.Regular.tag_drag
#print axioms Kasumi.Drive.Measurement.Regular.tag_temp
#print axioms Kasumi.Drive.Measurement.precision_of_spread
#print axioms Kasumi.Drive.Measurement.contrast_of_spread
#print axioms Kasumi.Drive.Measurement.Trial.window_spec
#print axioms Kasumi.Drive.Measurement.Regular.samples_valid
#print axioms Kasumi.Drive.Measurement.Regular.all_values
