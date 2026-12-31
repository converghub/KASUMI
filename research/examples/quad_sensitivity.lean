import quad_identity

/-! Explicit cell and primitive sensitivities on a space-time cube. -/
noncomputable section

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Bound Budget

/-- A two-point enclosure. The distance may be a displacement or a bound on
the error of a sample of a nonlinear primitive. -/
structure Spread (r x y : ℝ) (u : Budget) : Prop where
  left : |x| ≤ (u.value : ℝ)
  right : |y| ≤ (u.value : ℝ)
  gain : 0 ≤ u.slope
  delta : |x-y| ≤ (u.slope : ℝ)*r

namespace Spread
variable {r x y z w : ℝ} {u v : Budget}

theorem magnitude (h : Spread r x y u) : 0 ≤ (u.value : ℝ) :=
  (abs_nonneg _).trans h.left

theorem scalar {m : ℚ} (h : |x| ≤ (m:ℝ)) : Spread r x x (fixed m) :=
  ⟨h,h,le_rfl,by simp [fixed]⟩

theorem rational (r : ℝ) (q : ℚ) : Spread r q q (fixed |q|) :=
  scalar (by simp)

theorem constant {q : ℚ} (h : 0 ≤ q) : Spread r q q (fixed q) :=
  scalar (abs_le.mpr ⟨neg_le_self (Rat.cast_nonneg.mpr h),le_rfl⟩)

theorem same (h : Spread r x y u) (hx : z = x) (hy : w = y) :
    Spread r z w u := hx ▸ hy ▸ h

theorem neg (h : Spread r x y u) : Spread r (-x) (-y) u := by
  refine ⟨by simpa only [abs_neg] using h.left,by simpa only [abs_neg] using h.right,h.gain,?_⟩
  rw [show -x - -y = -(x-y) by ring, abs_neg]
  exact h.delta

theorem add (h : Spread r x y u) (g : Spread r z w v) :
    Spread r (x+z) (y+w) (u.plus v) := by
  refine ⟨?_,?_,add_nonneg h.gain g.gain,?_⟩
  · simpa only [plus,Rat.cast_add] using (abs_add_le x z).trans (add_le_add h.left g.left)
  · simpa only [plus,Rat.cast_add] using (abs_add_le y w).trans (add_le_add h.right g.right)
  rw [show x+z-(y+w)=x-y+(z-w) by ring]
  simpa only [plus,Rat.cast_add,add_mul] using
    (abs_add_le (x-y) (z-w)).trans (add_le_add h.delta g.delta)

theorem sub (h : Spread r x y u) (g : Spread r z w v) :
    Spread r (x-z) (y-w) (u.plus v) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : Spread r x y u) (g : Spread r z w v) :
    Spread r (x*z) (y*w) (u.times v) := by
  have hu : 0 ≤ u.value := Rat.cast_nonneg.mp h.magnitude
  have hv : 0 ≤ v.value := Rat.cast_nonneg.mp g.magnitude
  refine ⟨?_,?_,add_nonneg (mul_nonneg h.gain hv) (mul_nonneg hu g.gain),?_⟩
  · simpa only [times,Rat.cast_mul,abs_mul] using mul_le_mul h.left g.left (abs_nonneg _) h.magnitude
  · simpa only [times,Rat.cast_mul,abs_mul] using mul_le_mul h.right g.right (abs_nonneg _) h.magnitude
  rw [show x*z-y*w=(x-y)*z+y*(z-w) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul h.delta g.left (abs_nonneg _) ((abs_nonneg _).trans h.delta)
  have h₂ := mul_le_mul h.right g.delta (abs_nonneg _) h.magnitude
  exact (add_le_add h₁ h₂).trans_eq (by simp [times]; ring)

theorem sq (h : Spread r x y u) : Spread r (x^2) (y^2) u.square := by
  simpa only [pow_two] using h.mul h

theorem coord {n : ℕ} {R : ℚ} {p q : Space n} (hp : p ∈ closedBall 0 (R:ℝ))
    (hq : q ∈ closedBall 0 (R:ℝ)) (i : Fin n) :
    Spread (dist p q) (p i) (q i) ⟨R,1⟩ := by
  have b (y : Space n) (hy : y ∈ closedBall 0 (R:ℝ)) : |y i| ≤ (R:ℝ) := by
    rw [mem_closedBall,dist_zero_right] at hy
    exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm y i).trans hy)
  refine ⟨b _ hp,b _ hq,zero_le_one,?_⟩
  simpa only [Real.dist_eq,Rat.cast_one,one_mul] using dist_le_pi_dist p q i

theorem absolute (h : Spread r x y u) : Spread r |x| |y| u :=
  ⟨by simpa only [abs_abs] using h.left,by simpa only [abs_abs] using h.right,h.gain,
    (abs_abs_sub_abs_le _ _).trans h.delta⟩

theorem atan (h : Spread r x y u) :
    Spread r (Real.arctan x) (Real.arctan y) ⟨2,u.slope⟩ := by
  have b (a : ℝ) : |Real.arctan a| ≤ ((2:ℚ):ℝ) := by
    norm_num only [Rat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith [Real.pi_le_four,Real.neg_pi_div_two_lt_arctan a],
      by linarith [Real.pi_le_four,Real.arctan_lt_pi_div_two a]⟩
  refine ⟨b x,b y,h.gain,?_⟩
  have a := Bound.atan_diff x y
  simp only [Real.norm_eq_abs] at a
  exact a.trans h.delta

def expo (u : Budget) : Budget :=
  ⟨roundedExp u.value, roundedExp u.value * u.slope⟩

theorem exp (h : Spread r x y u) :
    Spread r (Real.exp x) (Real.exp y) (expo u) := by
  have he := roundedExp_ge (Rat.cast_nonneg.mp h.magnitude)
  have hf := (Real.exp_pos _).le.trans he
  have h₁ := (Real.exp_le_exp.mpr ((le_abs_self _).trans h.left)).trans he
  have h₂ := (Real.exp_le_exp.mpr ((le_abs_self _).trans h.right)).trans he
  refine ⟨(abs_of_pos (Real.exp_pos _)).trans_le h₁,(abs_of_pos (Real.exp_pos _)).trans_le h₂,
    mul_nonneg (Rat.cast_nonneg.mp hf) h.gain,?_⟩
  simpa only [expo,Rat.cast_mul,mul_assoc] using
    (Bound.exp_diff h₁ h₂).trans (mul_le_mul_of_nonneg_left h.delta hf)

end Spread

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Bound Budget

structure Trial where
  M : ℚ
  Y : ℚ
  Z : ℚ
  b : ℚ
  a : ℚ
  x : ℚ
  R : ℚ
  B : ℚ
  D : ℚ
  H : ℚ
  deriving Repr

namespace Trial

variable (q : Trial)

def s := q.M - q.x
def P := (4*q.x^2-1)/6
def A := (|q.Z|+|q.Y|)*q.R
def E := roundedExp q.A
def F := roundedExp (2*q.R)
def material := q.b^2+q.a^2

def speed (c : Bool) := if c then (q.x+2*(1/q.x))/3 else q.x
def gasP (c : Bool) := if c then q.P else 1/2

theorem speed_cast (hx : 1 < q.x) (c : Bool) :
    (q.speed c:ℝ) = Shock.velocityScale (wave q.x) c := by
  have h : (1:ℝ) < q.x := by exact_mod_cast hx
  cases c
  · simp [speed,Shock.velocityScale,wave_Q h]
  · rw [scale_eq h]
    simp [speed]

theorem pressure_cast (c : Bool) : (q.gasP c:ℝ) = gasHeat q.x c := by
  cases c <;> simp [gasP,P,gasHeat,pressure]

theorem material_cast : (q.material:ℝ) = (q.b:ℝ)^2+(q.a:ℝ)^2 := by simp [material]


end Trial

/-- Slope data for seven inputs. Keeping magnitudes fixed allows the same
product calculus for perturbations in position and primitive evaluation. -/
structure Rates where
  coord : ℚ
  profile : ℚ
  drift : ℚ
  angle : ℚ
  gate : ℚ
  derivative : ℚ
  trace : ℚ
  deriving Repr

namespace Trial

variable (q : Trial)

def space : Rates :=
  ⟨1,q.E*(|q.Z|+|q.Y|),2*q.F,1+|q.s|,q.D,q.H,q.D*max 1 |q.s|⟩

/-- The test and its derivative will be evaluated exactly at rational tags.
Only the two exponentials and the inverse tangent may change. -/
def roundoff : Rates := ⟨0,1,1,1,0,0,0⟩

def heatCap (u : Rates) : Budget :=
  ((fixed |trialHeat q.x|).times ⟨q.E,u.profile⟩).times ⟨q.B,u.trace⟩

def slipCap (u : Rates) : Budget :=
  (fixed 2).times ⟨q.B,u.trace⟩

def coreCap (u : Rates) : Budget :=
  ((fixed 4).times (Budget.mk q.F u.drift).square).plus
    ((fixed |44*q.material|).times (Budget.mk q.R u.coord).square)

def networkCap (u : Rates) : Budget :=
  let v := (fixed q.x).times ⟨q.E,u.profile⟩
  (((fixed 2).times v.square).plus ((fixed 8).times (v.plus (fixed q.x)).square)).plus
    (fixed |16*q.x^2|)

def dragCap (u : Rates) : Budget :=
  ((q.coreCap u).plus (q.networkCap u)).times ⟨q.B,u.gate⟩

def baseCap (u : Rates) : Budget :=
  ((((fixed 13).plus ((fixed 2).times ⟨q.R,u.coord⟩)).plus
     (Budget.mk q.F u.drift).square).plus ((fixed |4*q.material|).times ⟨q.R,u.coord⟩))

def energyCap (u : Rates) : Budget :=
  (((q.baseCap u).plus (fixed q.P)).plus ⟨2,u.angle⟩).times ⟨q.D,u.derivative⟩

def caps (u : Rates) : Fin 5 → Budget :=
  ![q.heatCap u, q.dragCap u, ⟨q.B,u.gate⟩, q.slipCap u, q.energyCap u]

def gradient (i : Fin 5) := (q.caps q.space i).slope
def sensitivity (i : Fin 5) := (q.caps roundoff i).slope

end Trial

structure Regular (q : Trial) (φ : Scalar) : Prop where
  left : 0 ≤ q.b
  right : 0 ≤ q.a
  strength : 1 < q.x
  size : 0 < q.R
  test : Envelope φ q.B q.D
  support : tsupport φ ⊆ closedBall (0:X) (q.R:ℝ)
  rate : 0 ≤ q.H
  time : ∀ p ∈ closedBall (0:X) (q.R:ℝ), ∀ z ∈ closedBall (0:X) (q.R:ℝ),
    |dx 0 φ p - dx 0 φ z| ≤ (q.H:ℝ)*dist p z

namespace Regular
variable {q : Trial} {φ : Scalar} (h : Regular q φ)
include h

theorem above : (1:ℝ) < q.x := by exact_mod_cast h.strength

theorem cap : 0 ≤ q.x := zero_le_one.trans h.strength.le

theorem radius : 0 < (q.R:ℝ) := Rat.cast_pos.mpr h.size

theorem value : 0 ≤ q.B := Rat.cast_nonneg.mp (value_nonneg h.test)
theorem slope : 0 ≤ q.D := Rat.cast_nonneg.mp (derivative_nonneg h.test)

theorem field (d : Readouts) :
    (Drive.field q.M q.Y q.Z q.b q.a q.x).eight φ d =
      totals (q.b:ℝ) q.a d.space d.time d.stopped (exact q.M q.Y q.Z q.b q.a q.x φ) :=
  canonical _ _ _ (Rat.cast_nonneg.mpr h.left) (Rat.cast_nonneg.mpr h.right) h.above h.test.test d

end Regular

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Bound Budget

/-- Real identities and rational calculations use the same polynomials.
For the pressure row, g is the gas pressure on the selected side. -/
def production {K : Type*} [Field K] (m x u p d : K) :=
  4*d^2 + (44*m)*p^2 + (2*u^2 + 8*(u-x)^2 + 16*x^2)

def content {K : Type*} [Field K] (m g t d w : K) :=
  13+2*t-d^2+(4*m)*t+g-w

def angular {K : Type*} [Field K] (Y Z x p z : K) := (-Z*p + Y*z)/x

variable {q : Trial} {φ : Scalar} {r : ℝ} {u : Rates}

namespace Trial
variable (q : Trial)

theorem speed_spec (h : 1 < q.x) (c : Bool) :
    |(q.speed c:ℝ)| ≤ (q.x:ℝ) := by
  have ht := scale_bounds c (show (1:ℝ) < q.x by exact_mod_cast h)
  rw [q.speed_cast h c,abs_of_nonneg ht.1]
  exact ht.2

theorem gas_spec (h : 1 < q.x) (c : Bool) :
    |(q.gasP c:ℝ)| ≤ (q.P:ℝ) := by
  have hq := (show (1:ℝ) < q.x by exact_mod_cast h).le
  have ht := gas_bound c hq le_rfl
  rw [q.pressure_cast c,abs_of_nonneg (le_trans (by norm_num) ht.1)]
  simpa only [P,pressure,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_one] using ht.2

theorem production_eq (h : 1 < q.x) (c : Bool) (p : X) :
    bodyDrag q.Y q.Z q.b q.a q.x φ c p =
      production (q.material:ℝ) q.x ((q.speed c : ℝ) *
        Real.exp (angular (q.Y:ℝ) q.Z q.x (p 2) (p 3))) (p 2) (Slide.drift p) * φ p := by
  have hx : (1:ℝ) < q.x := by exact_mod_cast h
  rw [bodyDrag,independent,offset,amplitude_eq _ _ hx,production,q.material_cast,q.speed_cast h]
  rfl

theorem content_eq (c : Bool) (p : X) :
    bodyEnergy q.M q.b q.a q.x φ c p =
      content (q.material:ℝ) (q.gasP c) (p 0) (Slide.drift p)
        (Real.arctan |p 1 - (q.s:ℝ)*p 0|) * dx 0 φ p := by
  rw [bodyEnergy,energy,baseline,content,q.pressure_cast c,q.material_cast,s,Rat.cast_sub]
  rfl

end Trial

namespace Spread

variable {x x' y y' z z' w w' v v' : ℝ}

theorem coefficient (r : ℝ) (n : ℚ) (hn : 0 ≤ n) {m : ℝ} (he : (n:ℝ) = m) :
    Spread r m m (fixed n) := he ▸ constant hn

theorem production_bound (h : 1 < q.x) (c : Bool)
    (hz : Spread r z z' ⟨q.E,u.profile⟩) (hy : Spread r y y' ⟨q.R,u.coord⟩)
    (hw : Spread r w w' ⟨q.F,u.drift⟩) (hv : Spread r v v' ⟨q.B,u.gate⟩) :
    Spread r
      (production (q.material:ℝ) q.x ((q.speed c:ℝ)*z) y w * v)
      (production (q.material:ℝ) q.x ((q.speed c:ℝ)*z') y' w' * v') (q.dragCap u) := by
  have a := (Spread.scalar (r:=r) (q.speed_spec h c)).mul hz
  have b := Spread.constant (r:=r) (zero_le_one.trans h.le)
  have p : Spread r (44*(q.material:ℝ)) (44*(q.material:ℝ)) (fixed |44*q.material|) :=
    scalar (by simp)
  have k : Spread r (16*(q.x:ℝ)^2) (16*(q.x:ℝ)^2) (fixed |16*q.x^2|) :=
    scalar (by simp)
  have u₁ := ((coefficient r 4 (by norm_num) (by norm_num : ((4:ℚ):ℝ)=4)).mul hw.sq).add (p.mul hy.sq)
  have u₂ := ((coefficient r 2 (by norm_num) (by norm_num : ((2:ℚ):ℝ)=2)).mul a.sq).add
    ((coefficient r 8 (by norm_num) (by norm_num : ((8:ℚ):ℝ)=8)).mul (a.sub b).sq)
  exact (u₁.add (u₂.add k)).mul hv

theorem content_bound (h : 1 < q.x) (c : Bool)
    (hx : Spread r x x' ⟨q.R,u.coord⟩) (hw : Spread r w w' ⟨q.F,u.drift⟩)
    (hy : Spread r y y' ⟨2,u.angle⟩) (hv : Spread r v v' ⟨q.D,u.derivative⟩) :
    Spread r
      (content (q.material:ℝ) (q.gasP c) x w y * v)
      (content (q.material:ℝ) (q.gasP c) x' w' y' * v') (q.energyCap u) := by
  have a := coefficient r 13 (by norm_num) (by norm_num : ((13:ℚ):ℝ)=13)
  have b := (coefficient r 2 (by norm_num) (by norm_num : ((2:ℚ):ℝ)=2)).mul hx
  have p : Spread r (4*(q.material:ℝ)) (4*(q.material:ℝ)) (fixed |4*q.material|) :=
    scalar (by simp)
  have g := Spread.scalar (r:=r) (q.gas_spec h c)
  exact (((((a.add b).sub hw.sq).add (p.mul hx)).add g).sub hy).mul hv

theorem heat_bound (hz : Spread r z z' ⟨q.E,u.profile⟩) (hv : Spread r v v' ⟨q.B,u.trace⟩) :
    Spread r (heat q.x * z * v) (heat q.x * z' * v') (q.heatCap u) := by
  have p : Spread r (heat q.x) (heat q.x) (fixed |trialHeat q.x|) :=
    scalar (by simp [heat_cast])
  exact (p.mul hz).mul hv

theorem slip_bound (hv : Spread r v v' ⟨q.B,u.trace⟩) :
    Spread r (2*v) (2*v') (q.slipCap u) :=
  (coefficient r 2 (by norm_num) (by norm_num : ((2:ℚ):ℝ)=2)).mul hv

end Spread

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Bound Budget

variable {q : Trial} {φ : Scalar}

theorem lift_dist (s : ℝ) (y z : Vec) : dist (face s y) (face s z) ≤
    max 1 |s| * dist y z := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (mul_nonneg
    (zero_le_one.trans (le_max_left 1 |s|)) dist_nonneg)]
  have aux (i : Axis) : |y i-z i| ≤ max 1 |s| * dist y z := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist y z i).trans (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  fin_cases i
  · exact aux 0
  · change |s*y 0 - s*z 0| ≤ _
    rw [← mul_sub,abs_mul,← Real.dist_eq]
    exact mul_le_mul (le_max_right _ _) (dist_le_pi_dist y z 0) dist_nonneg
      (zero_le_one.trans (le_max_left _ _))
  · exact aux 1
  · exact aux 2

namespace Regular
variable (h : Regular q φ)
include h

theorem profile {r p p' t t' : ℝ}
    (hp : Spread r p p' ⟨q.R,1⟩) (ht : Spread r t t' ⟨q.R,1⟩) :
    Spread r (Real.exp (angular (q.Y:ℝ) q.Z q.x p t))
      (Real.exp (angular (q.Y:ℝ) q.Z q.x p' t')) ⟨q.E,q.space.profile⟩ := by
  have g := ((Spread.rational r q.Z).neg.mul hp).add ((Spread.rational r q.Y).mul ht)
  have z : Spread r (1/(q.x:ℝ)) (1/(q.x:ℝ)) (fixed 1) := by
    refine Spread.scalar ?_
    rw [abs_of_pos (by have := h.above; positivity),Rat.cast_one]
    exact one_div_le_one_div_of_le (by norm_num) h.above.le |>.trans_eq (by norm_num)
  have s := (g.mul z).exp
  have e (w a : ℝ) : (-(q.Z:ℝ)*w+q.Y*a)*(1/(q.x:ℝ)) = angular (q.Y:ℝ) q.Z q.x w a := by
    unfold angular
    ring
  rw [e,e] at s
  simpa [Spread.expo,Trial.space,Trial.E,Trial.A,fixed,times,plus,add_mul] using s

omit h

theorem drift {p z : X} (hp : p ∈ closedBall 0 (q.R:ℝ)) (hz : z ∈ closedBall 0 (q.R:ℝ)) :
    Spread (dist p z) (Slide.drift p) (Slide.drift z) ⟨q.F,q.space.drift⟩ := by
  have a := Spread.coefficient (dist p z) 2 (by norm_num) (by norm_num : ((2:ℚ):ℝ) = 2)
  have v := (a.neg.mul (Spread.coord hp hz 0)).exp
  simpa [Spread.expo,Trial.space,Trial.F,fixed,times,Slide.drift,mul_comm] using v

theorem bend {p z : X} (hp : p ∈ closedBall 0 (q.R:ℝ)) (hz : z ∈ closedBall 0 (q.R:ℝ)) :
    Spread (dist p z) (Real.arctan |p 1 - (q.s:ℝ)*p 0|)
      (Real.arctan |z 1 - (q.s:ℝ)*z 0|) ⟨2,q.space.angle⟩ := by
  have a := (Spread.coord hp hz 1).sub ((Spread.rational _ q.s).mul (Spread.coord hp hz 0))
  simpa [Trial.space,plus,times,fixed] using a.absolute.atan

include h

theorem gate (p z : X) : Spread (dist p z) (φ p) (φ z) ⟨q.B,q.space.gate⟩ :=
  ⟨h.test.values _,h.test.values _,h.slope,translate h.test _ _⟩

theorem testTime {p z : X} (hp : p ∈ closedBall 0 (q.R:ℝ)) (hz : z ∈ closedBall 0 (q.R:ℝ)) :
    Spread (dist p z) (dx 0 φ p) (dx 0 φ z) ⟨q.D,q.space.derivative⟩ :=
  ⟨derivative h.test _ _,derivative h.test _ _,h.rate,h.time _ hp _ hz⟩

theorem faceGate (y z : Vec) :
    Spread (dist y z) (φ (face (q.M-q.x:ℝ) y)) (φ (face (q.M-q.x:ℝ) z)) ⟨q.B,q.space.trace⟩ := by
  refine ⟨h.test.values _,h.test.values _,mul_nonneg h.slope (zero_le_one.trans (le_max_left _ _)),?_⟩
  refine (translate h.test _ _).trans ?_
  have g := mul_le_mul_of_nonneg_left (lift_dist (q.M-q.x:ℝ) y z) (derivative_nonneg h.test)
  simpa [Trial.space, Trial.s, mul_assoc] using g

end Regular

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Bound Budget

namespace Trial

variable (q : Trial) (φ : Scalar)
def shock := sheetHeat q.s q.Y q.Z q.x φ
def slip := sheetSlip q.s φ
def drag := bodyDrag q.Y q.Z q.b q.a q.x φ
def temp := bodyEnergy q.M q.b q.a q.x φ
def hgt := height q.s

def integrals : Fin 5 → ℝ := exact q.M q.Y q.Z q.b q.a q.x φ

theorem values : q.integrals φ =
    ![∫ y, q.shock φ y, ∫ p, sample q.s (q.drag φ) p, ∫ p, φ p,
      ∫ y, q.slip φ y, ∫ p, sample q.s (q.temp φ) p] := by
  simp only [integrals,exact,shock,slip,drag,temp,s,Rat.cast_sub]

end Trial

/-- Norm and slope on the whole closed cube and vanishing outside it. -/
structure CompactSlope {n : ℕ} (R : ℚ) (f : Space n → ℝ) (u : Budget) : Prop where
  zero : ∀ p ∉ closedBall (0:Space n) (R:ℝ), f p = 0
  control : ∀ p ∈ closedBall (0:Space n) (R:ℝ), ∀ z ∈ closedBall (0:Space n) (R:ℝ),
    Spread (dist p z) (f p) (f z) u

namespace CompactSlope
variable {n : ℕ} {R : ℚ} {f : Space n → ℝ} {u : Budget} (k : CompactSlope R f u)
include k

theorem nonneg (hr : 0 ≤ R) : 0 ≤ u.slope := by
  have h : (0:Space n) ∈ closedBall 0 (R:ℝ) := mem_closedBall_self (Rat.cast_nonneg.mpr hr)
  exact (k.control 0 h 0 h).gain

theorem rate (p : Space n) (hp : p ∈ closedBall 0 (R:ℝ)) (z : Space n) (hz : z ∈ closedBall 0 (R:ℝ)) :
    |f p - f z| ≤ (u.slope:ℝ)*dist p z := (k.control p hp z hz).delta

end CompactSlope

namespace Regular
variable {q : Trial} {φ : Scalar} (h : Regular q φ)
include h

theorem shock : CompactSlope q.R (q.shock φ) (q.heatCap q.space) := by
  constructor
  · intro y hy
    rw [Trial.shock,sheetHeat,Trial.s,Rat.cast_sub,face_zero q.M h.above h.radius.le h.support hy,
      mul_zero]
  · intro y hy z hz
    simp only [Trial.shock,sheetHeat,Trial.s,Rat.cast_sub]
    exact Spread.heat_bound (q:=q) (u:=q.space)
      (h.profile (Spread.coord hy hz 1) (Spread.coord hy hz 2)) (h.faceGate _ _)

theorem slip : CompactSlope q.R (q.slip φ) (q.slipCap q.space) := by
  constructor
  · intro y hy
    rw [Trial.slip,sheetSlip,Trial.s,Rat.cast_sub,face_zero q.M h.above h.radius.le h.support hy,
      mul_zero]
  · intro y _ z _
    simp only [Trial.slip,sheetSlip,Trial.s,Rat.cast_sub]
    exact Spread.slip_bound (q:=q) (u:=q.space) (h.faceGate _ _)

theorem testSlope : CompactSlope q.R φ ⟨q.B,q.D⟩ :=
  ⟨fun _ p => window_zero h.support p,fun _ _ _ _ => h.gate _ _⟩

theorem drag (c : Bool) : CompactSlope q.R (q.drag φ c) (q.dragCap q.space) := by
  constructor
  · intro y hy
    rw [Trial.drag,bodyDrag,window_zero h.support hy,mul_zero]
  · intro y hy z hz
    simp only [Trial.drag,q.production_eq h.strength]
    exact Spread.production_bound (u:=q.space) h.strength c
      (h.profile (Spread.coord hy hz 2) (Spread.coord hy hz 3))
      (Spread.coord hy hz 2) (drift hy hz) (h.gate _ _)

theorem temp (c : Bool) : CompactSlope q.R (q.temp φ c) (q.energyCap q.space) := by
  constructor
  · intro y hy
    rw [Trial.temp,bodyEnergy,dx_zero (fun hn => hy (h.support hn)),mul_zero]
  · intro y hy z hz
    simp only [Trial.temp,q.content_eq]
    exact Spread.content_bound (u:=q.space) h.strength c
      (Spread.coord hy hz 0) (drift hy hz) (bend hy hz) (h.testTime hy hz)

theorem positive (i : Fin 5) : 0 ≤ q.gradient i := by
  fin_cases i
  · exact h.shock.nonneg h.size.le
  · exact (h.drag false).nonneg h.size.le
  · exact h.slope
  · exact h.slip.nonneg h.size.le
  · exact (h.temp false).nonneg h.size.le

end Regular

end Kasumi.Drive.Measurement

end

#print axioms Kasumi.Drive.Measurement.Spread.magnitude
#print axioms Kasumi.Drive.Measurement.Spread.scalar
#print axioms Kasumi.Drive.Measurement.Spread.rational
#print axioms Kasumi.Drive.Measurement.Spread.constant
#print axioms Kasumi.Drive.Measurement.Spread.same
#print axioms Kasumi.Drive.Measurement.Spread.neg
#print axioms Kasumi.Drive.Measurement.Spread.add
#print axioms Kasumi.Drive.Measurement.Spread.sub
#print axioms Kasumi.Drive.Measurement.Spread.mul
#print axioms Kasumi.Drive.Measurement.Spread.sq
#print axioms Kasumi.Drive.Measurement.Spread.coord
#print axioms Kasumi.Drive.Measurement.Spread.absolute
#print axioms Kasumi.Drive.Measurement.Spread.atan
#print axioms Kasumi.Drive.Measurement.Spread.exp
#print axioms Kasumi.Drive.Measurement.Trial.speed_cast
#print axioms Kasumi.Drive.Measurement.Trial.pressure_cast
#print axioms Kasumi.Drive.Measurement.Trial.material_cast
#print axioms Kasumi.Drive.Measurement.Regular.above
#print axioms Kasumi.Drive.Measurement.Regular.cap
#print axioms Kasumi.Drive.Measurement.Regular.radius
#print axioms Kasumi.Drive.Measurement.Regular.value
#print axioms Kasumi.Drive.Measurement.Regular.slope
#print axioms Kasumi.Drive.Measurement.Regular.field
#print axioms Kasumi.Drive.Measurement.Trial.speed_spec
#print axioms Kasumi.Drive.Measurement.Trial.gas_spec
#print axioms Kasumi.Drive.Measurement.Trial.production_eq
#print axioms Kasumi.Drive.Measurement.Trial.content_eq
#print axioms Kasumi.Drive.Measurement.Spread.coefficient
#print axioms Kasumi.Drive.Measurement.Spread.production_bound
#print axioms Kasumi.Drive.Measurement.Spread.content_bound
#print axioms Kasumi.Drive.Measurement.Spread.heat_bound
#print axioms Kasumi.Drive.Measurement.Spread.slip_bound
#print axioms Kasumi.Drive.Measurement.lift_dist
#print axioms Kasumi.Drive.Measurement.Regular.profile
#print axioms Kasumi.Drive.Measurement.Regular.drift
#print axioms Kasumi.Drive.Measurement.Regular.bend
#print axioms Kasumi.Drive.Measurement.Regular.gate
#print axioms Kasumi.Drive.Measurement.Regular.testTime
#print axioms Kasumi.Drive.Measurement.Regular.faceGate
#print axioms Kasumi.Drive.Measurement.Trial.values
#print axioms Kasumi.Drive.Measurement.CompactSlope.nonneg
#print axioms Kasumi.Drive.Measurement.CompactSlope.rate
#print axioms Kasumi.Drive.Measurement.Regular.shock
#print axioms Kasumi.Drive.Measurement.Regular.slip
#print axioms Kasumi.Drive.Measurement.Regular.testSlope
#print axioms Kasumi.Drive.Measurement.Regular.drag
#print axioms Kasumi.Drive.Measurement.Regular.temp
#print axioms Kasumi.Drive.Measurement.Regular.positive
