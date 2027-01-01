import grid_snapshot
import grid_tank
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A fixed three-dimensional velocity-gradient test, with rigorous discriminant error and a pair of non-real conjugate eigenvalues. -/
noncomputable section

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Rotation

/-- Trace, sum of principal minors and determinant. We use the usual
polynomial discriminant, which is negative for a non-real conjugate pair. -/
noncomputable def disc (t s p : ℝ) : ℝ :=
  t^2*s^2 - 4*s^3 - 4*t^3*p - 27*p^2 + 18*t*s*p

theorem big (t s p B : ℝ) (hb : 1 + |t| + |s| + |p| ≤ B) :
    0 ≤ B^3 - t*B^2 + s*B - p := by
  have h : 1 ≤ B := by linarith [abs_nonneg t,abs_nonneg s,abs_nonneg p]
  have hr : 0 ≤ B := by linarith
  have hs : B ≤ B^2 := by nlinarith
  have h₁ : t * B^2 ≤ |t| * B^2 := by gcongr; exact le_abs_self _
  have h₂ : -s * B ≤ |s| * B^2 :=
    (mul_le_mul_of_nonneg_right (neg_le_abs s) hr).trans
      (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
  have h₃ : p ≤ |p| * B^2 :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (h.trans hs))
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg B)]

theorem root (t s p : ℝ) : ∃ r : ℝ, r^3-t*r^2+s*r-p = 0 := by
  let B := 1 + |t| + |s| + |p|
  let f := fun r : ℝ => r^3-t*r^2+s*r-p
  have hb : -B ≤ B := neg_le_self (by unfold B; positivity)
  have hf : ContinuousOn f (Set.Icc (-B) B) := by unfold f; fun_prop
  have hh := big (-t) s (-p) B (by simp [B])
  obtain ⟨r,_,v⟩ := intermediate_value_Icc hb hf
    (show 0 ∈ Set.Icc (f (-B)) (f B) from
      ⟨by dsimp [f]; linarith, big t s p B le_rfl⟩)
  exact ⟨r,v⟩

theorem quadratic {t s p r : ℝ} (hd : disc t s p < 0)
    (hr : r^3-t*r^2+s*r-p = 0) :
    0 < 4*(r^2-t*r+s)-(r-t)^2 := by
  have h : disc t s p =
      - (4*(r^2-t*r+s)-(r-t)^2)*(3*r^2-2*t*r+s)^2 := by
    rw [disc,show p = r^3-t*r^2+s*r by linarith]
    ring
  rw [h] at hd
  by_contra! hn
  exact (not_lt.mpr (mul_nonneg (neg_nonneg.mpr hn) (sq_nonneg _))) hd

end Rotation

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Rotation

theorem pair {t s p : ℝ} (hd : disc t s p < 0) :
    ∃ z : ℂ, 0 < z.im ∧ z^3-t*z^2+s*z-p = 0 ∧
      let y := starRingEnd ℂ z
      y^3-t*y^2+s*y-p = 0 := by
  obtain ⟨r,hr⟩ := root t s p
  let d := 4*(r^2-t*r+s)-(r-t)^2
  have h : 0 < d := quadratic hd hr
  let b : ℂ := ↑(Real.sqrt d)
  let z : ℂ := ((t:ℂ)-r)/2 + b*Complex.I/2
  have hb : b^2 = (d:ℂ) := by
    unfold b
    rw [← Complex.ofReal_pow,Real.sq_sqrt h.le]
  have hz : 0 < z.im := by
    simp [z,b,Complex.div_ofNat_im,Complex.mul_I_im]
    positivity
  have hf : ((z-((t:ℂ)-r)/2)^2 + d/4 : ℂ) = 0 := by
    rw [show z-((t:ℂ)-r)/2 = b*Complex.I/2 by unfold z; ring,
      div_pow,mul_pow,Complex.I_sq,hb]
    ring
  have he : z^3-t*z^2+s*z-p = 0 := by
    rw [show p = r^3-t*r^2+s*r by linarith]
    have hv := congrArg (fun u : ℂ => (z-r)*u) hf
    dsimp only [d] at hv
    push_cast at hv ⊢
    linear_combination hv
  refine ⟨z,hz,he,?_⟩
  simpa using congrArg (starRingEnd ℂ) he

end Rotation

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Rotation

abbrev Tensor (α : Type) := Matrix (Fin 3) (Fin 3) α

def trace {α : Type} [Add α] (A : Tensor α) := A 0 0 + A 1 1 + A 2 2

def minor {α : Type} [Add α] [Sub α] [Mul α] (A : Tensor α) :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
    (A 1 1 * A 2 2 - A 1 2 * A 2 1)

def determinant {α : Type} [Add α] [Sub α] [Mul α] (A : Tensor α) :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
    A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
    A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

noncomputable def discriminant (A : Tensor ℝ) := disc (trace A) (minor A) (determinant A)

theorem characteristic (A : Tensor ℝ) (z : ℂ) :
    (z • (1 : Tensor ℂ) - A.map Complex.ofReal).det =
       z^3-trace A*z^2+minor A*z-determinant A := by
  rw [Matrix.det_fin_three]
  simp [Matrix.one_apply,trace,minor,determinant, show (1:Fin 3) ≠ 2 by decide,
    show (2:Fin 3) ≠ 1 by decide,show (2:Fin 3) ≠ 0 by decide,show (0:Fin 3) ≠ 2 by decide]
  ring

def Eigen (A : Tensor ℝ) (z : ℂ) :=
  ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (A.map Complex.ofReal).mulVec v = z • v

def Swirling (A : Tensor ℝ) :=
  ∃ z : ℂ, 0 < z.im ∧ Eigen A z ∧ Eigen A (starRingEnd ℂ z)

theorem eigen (A : Tensor ℝ) (z : ℂ)
    (h : z^3-trace A*z^2+minor A*z-determinant A = 0) : Eigen A z := by
  obtain ⟨v,hn,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    ((characteristic A z).trans h)
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,sub_eq_zero] at hv
  exact ⟨v,hn,hv.symm⟩

theorem swirling {A : Tensor ℝ} (h : discriminant A < 0) : Swirling A := by
  obtain ⟨z,hz,a,b⟩ := pair h
  exact ⟨z,hz,eigen A _ a,eigen A _ b⟩

end Rotation

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Reading
/-- Rational centre-radius arithmetic. The two absolute centre factors
and the product of radii are all needed in the multiplication. -/
def plus (a b : Reading) : Reading := ⟨a.value+b.value,a.radius+b.radius⟩
def times (a b : Reading) : Reading :=
  ⟨a.value*b.value,|a.value| * b.radius + |b.value| * a.radius + a.radius*b.radius⟩

scoped instance : Add Reading := ⟨plus⟩
scoped instance : Sub Reading := ⟨difference⟩
scoped instance : Mul Reading := ⟨times⟩

variable {a b : Reading} {x y : ℝ}

theorem add (ha : a.Valid x) (hb : b.Valid y) : Valid (a+b) (x+y) := by
  change (a.plus b).Valid _
  simp only [plus,Valid,Rat.cast_add]
  rw [show (a.value:ℝ)+b.value-(x+y) = (a.value-x)+(b.value-y) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem sub (ha : a.Valid x) (hb : b.Valid y) : Valid (a-b) (x-y) := subtract ha hb

theorem mul (ha : a.Valid x) (hb : b.Valid y) : Valid (a*b) (x*y) := by
  change (a.times b).Valid _
  simp only [times,Valid,Rat.cast_add,Rat.cast_mul,Rat.cast_abs]
  rw [show (a.value:ℝ)*b.value-x*y =
    a.value*(b.value-y)+b.value*(a.value-x)-(a.value-x)*(b.value-y) by ring]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem negative (ha : a.Valid x) (h : a.value+a.radius < 0) : x < 0 := by
  have hh : (a.value:ℝ) + a.radius < 0 := by exact_mod_cast h
  have := (neg_le_abs _).trans ha
  linarith

end Reading

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Rotation

open scoped Reading

variable {A : Tensor ℝ} {B : Tensor Reading}

theorem trace_bound (h : ∀ i j, (B i j).Valid (A i j)) :
    (trace B).Valid (trace A) :=
  Reading.add (Reading.add (h 0 0) (h 1 1)) (h 2 2)

theorem minor_bound (h : ∀ i j, (B i j).Valid (A i j)) :
    (minor B).Valid (minor A) := by
  have p (i j k l) := Reading.mul (h i j) (h k l)
  exact Reading.add (Reading.add (Reading.sub (p 0 0 1 1) (p 0 1 1 0))
    (Reading.sub (p 0 0 2 2) (p 0 2 2 0))) (Reading.sub (p 1 1 2 2) (p 1 2 2 1))

theorem determinant_bound (h : ∀ i j, (B i j).Valid (A i j)) :
    (determinant B).Valid (determinant A) := by
  have p (i j k l) := Reading.mul (h i j) (h k l)
  exact Reading.add (Reading.sub
    (Reading.mul (h 0 0) (Reading.sub (p 1 1 2 2) (p 1 2 2 1)))
    (Reading.mul (h 0 1) (Reading.sub (p 1 0 2 2) (p 1 2 2 0))))
    (Reading.mul (h 0 2) (Reading.sub (p 1 0 2 1) (p 1 1 2 0)))

def estimate (t s p : Reading) :=
  t*t*(s*s) - (s*s*s).weight 4 - (t*t*t*p).weight 4 -
    (p*p).weight 27 + (t*s*p).weight 18

def evaluate (B : Tensor Reading) := estimate (trace B) (minor B) (determinant B)

theorem estimate_bound {t s p : Reading} {x y z : ℝ} (ht : t.Valid x)
    (hs : s.Valid y) (hp : p.Valid z) : (estimate t s p).Valid (disc x y z) := by
  have h₁ := Reading.mul (Reading.mul ht ht) (Reading.mul hs hs)
  have h₂ := Reading.scaled (Reading.mul (Reading.mul hs hs) hs) 4
  have h₃ := Reading.scaled (Reading.mul (Reading.mul (Reading.mul ht ht) ht) hp) 4
  have h₄ := Reading.scaled (Reading.mul hp hp) 27
  have h₅ := Reading.scaled (Reading.mul (Reading.mul ht hs) hp) 18
  have r := Reading.add (Reading.sub (Reading.sub (Reading.sub h₁ h₂) h₃) h₄) h₅
  unfold estimate disc
  push_cast at r
  convert r using 1
  ring

theorem evaluate_bound (h : ∀ i j, (B i j).Valid (A i j)) :
    (evaluate B).Valid (discriminant A) :=
  estimate_bound (trace_bound h) (minor_bound h) (determinant_bound h)

theorem detected (h : ∀ i j, (B i j).Valid (A i j))
    (hs : (evaluate B).value + (evaluate B).radius < 0) : Swirling A :=
  swirling (Reading.negative (evaluate_bound h) hs)

end Rotation

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Rotation

open scoped Reading
open Tank

/-- Fixed vertex obtained by rounding the prescribed vortex centre.
Index ties go to the high side. No search over the resulting field. -/
def base (d : ℕ) : Cell :=
  ⟨(31*d+10)/20-1,(3*d+2)/4-1,(d+1)/2-1⟩

def cube (c : Cell) : List Cell :=
  let lower := [c,c.right,c.above,c.right.above]
  lower ++ lower.map (next .z)

def immersed (g : Tank) (c : Cell) : Prop :=
  ∀ u ∈ cube c, u.x < 2*g.d ∧ u.y < g.d ∧ u.z < g.d ∧ g.phase u = .gas

def gasDecision (g : Tank) (c : Cell) : Decidable (immersed g c) := by
  unfold immersed
  infer_instance

def axis (i : Fin 3) : Axis := ![Axis.x,Axis.y,Axis.z] i

def other (i j : Fin 3) : Axis :=
  if i ≠ 0 ∧ j ≠ 0 then .x else if i ≠ 1 ∧ j ≠ 1 then .y else .z

abbrev Tap := Option ℕ × Option ℕ

/-- Diagonals average eight normal differences. Off-diagonal terms
average the two edge differences on opposite sides of the vertex. -/
def taps (g : Tank) (c : Cell) (i j : Fin 3) : List Tap :=
  let a := axis i
  let b := axis j
  if i = j then (cube c).map fun l => (g.east a l,g.west a l)
  else [c,next (other i j) c].map fun l => (g.east a (next b l),g.east a l)

def weight (g : Tank) (i j : Fin 3) : ℚ :=
  (g.d:ℚ) / if i=j then 8 else 2

def readFace (v : Fin n → Reading) : Option ℕ → Reading
  | none => ⟨0,0⟩
  | some j => if h : j < n then v ⟨j,h⟩ else ⟨0,0⟩

def readSum (f : Option ℕ → Reading) : List Tap → Reading
  | [] => ⟨0,0⟩
  | (i,j) :: rest => (f i - f j) + readSum f rest

noncomputable def exactSum (f : Option ℕ → ℝ) : List Tap → ℝ
  | [] => 0
  | (i,j) :: rest => (f i - f j) + exactSum f rest

def gradient (g : Tank) (c : Cell) (v : Fin n → Reading) : Tensor Reading :=
  Matrix.of fun i j => (readSum (readFace v) (taps g c i j)).weight (weight g i j)

noncomputable def physical (g : Tank) (c : Cell) (v : Fin n → ℝ) : Tensor ℝ :=
  Matrix.of fun i j => (weight g i j:ℝ) *
    exactSum (point (extend v)) (taps g c i j)

variable {v : Fin n → Reading} {x : Fin n → ℝ}

theorem read_valid (h : ∀ j, (v j).Valid (x j)) (i : Option ℕ) :
    (readFace v i).Valid (point (extend x) i) := by
  cases i with
  | none => simp [Reading.Valid,readFace,point]
  | some j =>
    by_cases hj : j < n
    · simpa [readFace,point,extend,hj] using h ⟨j,hj⟩
    simp [Reading.Valid,readFace,point,extend,hj]

theorem sum_valid (h : ∀ j, (v j).Valid (x j)) (L : List Tap) :
    (readSum (readFace v) L).Valid (exactSum (point (extend x)) L) := by
  induction L with
  | nil => simp [Reading.Valid,readSum,exactSum]
  | cons tap L ih =>
    obtain ⟨i,j⟩ := tap
    exact Reading.add (Reading.sub (read_valid h i) (read_valid h j)) ih

theorem gradient_valid (g : Tank) (c : Cell) (h : ∀ j, (v j).Valid (x j)) (i j : Fin 3) :
    (gradient g c v i j).Valid (physical g c x i j) :=
  Reading.scaled (sum_valid h (taps g c i j)) (weight g i j)

def test (g : Tank) (c : Cell) (z : Reading) : Bool :=
  @decide _ (gasDecision g c) && decide (z.value + z.radius < 0)

theorem check_valid {g : Tank} {c : Cell} (h : ∀ j, (v j).Valid (x j))
    (t : test g c (evaluate (gradient g c v)) = true) :
    immersed g c ∧ Swirling (physical g c x) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at t
  exact ⟨t.1,detected (gradient_valid g c h) t.2⟩

end Rotation

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Rotation

def readings (count : ℕ) (v : Array ℤ) (scale : ℤ) (delta : ℚ) :=
  fun i : Fin count => Reading.mk ((get v i:ℚ)/scale) delta

def inspect (g : Tank) (count : ℕ) (v : Array ℤ) (scale : ℤ) (delta : ℚ) :=
  evaluate (gradient g (base g.d) (readings count v scale delta))

structure At (g : Tank) (v : Fin n → ℝ) (b : Reading) : Prop where
  valid : b.Valid (discriminant (physical g (base g.d) v))
  sound : test g (base g.d) b = true →
    immersed g (base g.d) ∧ Swirling (physical g (base g.d) v)

theorem obtain_at (g : Tank) (v : Fin n → ℝ) (w : Array ℤ) (scale : ℤ) (delta : ℚ)
    (h : ∀ i, |(get w i.val:ℝ) / scale - v i| ≤ (delta:ℝ)) :
    At g v (inspect g n w scale delta) := by
  have he (i : Fin n) : (readings n w scale delta i).Valid (v i) := by
    simpa [Reading.Valid,readings] using h i
  exact ⟨evaluate_bound (gradient_valid _ _ he),check_valid he⟩

end Rotation

namespace Archive
open Rotation
variable (a : Archive m u K) (g : Tank)

def originProbe :=
  inspect g m.m2.size (a.motion 0).V m.S 0

def timeProbe (p : Slice) (e : Envelope) :=
  inspect g m.m2.size (a.recordedV p) Reading.scale (Reading.radiusFor e.correctedV)

theorem vortex_start (hc : m.check = true) {X : Path m.Col}
    (hi : X 0 0 = (a.run hc).states 0) :
    At g (X 0 0).2 (a.originProbe g) := by
  rw [hi]
  refine obtain_at g _ _ _ _ fun i => ?_
  change |(get (a.motion 0).V i.val:ℝ) / m.S - (get (a.motion 0).V i.val:ℝ) / m.S| ≤ _
  simp

theorem vortex (hc : m.check = true) {p : Slice} {X : Path m.Col} {e : Envelope}
    (h : a.Rendered p hc X e) :
    At g (X p.n (p.localTime (a.run hc).step)).2 (a.timeProbe g p e) :=
  obtain_at g _ _ _ _ fun i => (h i).2

end Archive

end Kasumi.Grid.Integer.Sparse

end

#print axioms Kasumi.Grid.Integer.Sparse.Rotation.big
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.root
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.quadratic
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.pair
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.characteristic
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.eigen
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.swirling
#print axioms Kasumi.Grid.Integer.Sparse.Reading.add
#print axioms Kasumi.Grid.Integer.Sparse.Reading.sub
#print axioms Kasumi.Grid.Integer.Sparse.Reading.mul
#print axioms Kasumi.Grid.Integer.Sparse.Reading.negative
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.trace_bound
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.minor_bound
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.determinant_bound
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.estimate_bound
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.evaluate_bound
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.detected
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.read_valid
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.sum_valid
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.gradient_valid
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.check_valid
#print axioms Kasumi.Grid.Integer.Sparse.Rotation.obtain_at
#print axioms Kasumi.Grid.Integer.Sparse.Archive.vortex_start
#print axioms Kasumi.Grid.Integer.Sparse.Archive.vortex
