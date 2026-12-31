import GeneralConservative
import GeneralGraph
import GeneralRecovery
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! WP 47. Componentwise bounds on tested heat release over moving domains.
The first argument of Gap is the quantity being enclosed, the second is
the numerical centre. No discrepancy formula uses an exact centre. -/
noncomputable section
namespace Kasumi.Validation.Heat
open General Coupled MeasureTheory Finset

def Gap (x y r : ℝ) : Prop := |x - y| ≤ r

/-- Centred product radius, including the mixed error. -/
def cross (a b r s : ℝ) : ℝ := |a| * s + |b| * r + r * s

section ScalarErrors
variable {x y a b r s : ℝ}

theorem exact_value (x : ℝ) : Gap x x 0 := by simp [Gap]

namespace Gap

theorem nonnegative (h : Gap x a r) : 0 ≤ r := (abs_nonneg _).trans h

theorem symm (h : Gap x a r) : Gap a x r := by
  rw [Gap, abs_sub_comm]; exact h

theorem loosen (h : Gap x a r) (hs : r ≤ s) : Gap x a s := le_trans h hs

theorem chain (h : Gap x y r) (k : Gap y a s) : Gap x a (r+s) :=
  (abs_sub_le _ y _).trans (add_le_add h k)

theorem add (h : Gap x a r) (k : Gap y b s) : Gap (x+y) (a+b) (r+s) := by
  rw [Gap, show x+y-(a+b) = (x-a)+(y-b) by ring]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem neg (h : Gap x a r) : Gap (-x) (-a) r := by
  rw [Gap, neg_sub_neg]
  exact h.symm

theorem sub (h : Gap x a r) (k : Gap y b s) : Gap (x-y) (a-b) (r+s) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem half (h : Gap x a r) : Gap (x/2) (a/2) (r/2) := by
  rw [Gap, ← sub_div, abs_div, abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right h zero_le_two

theorem mul (h : Gap x a r) (k : Gap y b s) : Gap (x*y) (a*b) (cross a b r s) := by
  rw [Gap, show x*y-a*b = (a*(y-b)+b*(x-a))+(x-a)*(y-b) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left k (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul h k (abs_nonneg _) h.nonnegative

end Gap

theorem sum_gap {A : Type*} {f g r : A → ℝ} (D : Finset A) (h : ∀ i, Gap (f i) (g i) (r i)) :
    Gap (∑ i ∈ D, f i) (∑ i ∈ D, g i) (∑ i ∈ D, r i) := by
  rw [Gap, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i)

/-- Lipschitz conversion also accounts for an offset at the computed site. -/
theorem shifted {f g : X → ℝ} {u v : X} {L d : ℝ}
    (hf : |f u - f v| ≤ L * dist u v) (hL : 0 ≤ L)
    (hv : dist u v ≤ d) (he : Gap (f v) (g v) r) : Gap (f u) (g v) (L*d+r) :=
  Gap.chain (a := g v) (y := f v) (r := L*d)
    (hf.trans (mul_le_mul_of_nonneg_left hv hL)) he

end ScalarErrors

section Measures
variable {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
  {μ : Measure A} {ν : Measure D}

theorem integral_gap {f g r : A → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hr : Integrable r μ)
    (h : ∀ᵐ a ∂μ, Gap (f a) (g a) (r a)) :
    Gap (∫ a, f a ∂μ) (∫ a, g a ∂μ) (∫ a, r a ∂μ) := by
  rw [Gap, ← integral_sub hf hg]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae (hf.sub hg).abs hr h)

/-- Coordinates on a single volume or surface measure. Zero weight is allowed. -/
structure Chart (A D : Type*) where
  atSite : A → D
  jac : A → ℝ

structure Represents (P : Chart A D) (μ : Measure A) (ν : Measure D) : Prop where
  site : Measurable P.atSite
  weight : Measurable P.jac
  sign : ∀ a, 0 ≤ P.jac a
  law : (μ.withDensity (fun a => ENNReal.ofReal (P.jac a))).map P.atSite = ν

def identityChart (A : Type*) : Chart A A := ⟨id, fun _ => 1⟩

theorem identity_law (μ : Measure A) : Represents (identityChart A) μ μ := by
  refine ⟨measurable_id, measurable_const, fun _ => zero_le_one, ?_⟩
  simp only [identityChart, Measure.map_id, ENNReal.ofReal_one]
  exact withDensity_one

def masked (s : Set A) : Chart A A := ⟨id, s.indicator (fun _ => 1)⟩

theorem mask_law (μ : Measure A) {s : Set A} (hs : MeasurableSet s) :
    Represents (masked s) μ (μ.restrict s) := by
  refine ⟨measurable_id, measurable_const.indicator hs, fun a => ?_, ?_⟩
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · have e : (fun a => ENNReal.ofReal ((masked s).jac a)) = s.indicator (1 : A → ENNReal) := by
      funext a
      by_cases ha : a ∈ s <;> simp [masked, ha]
    rw [e, withDensity_indicator hs, withDensity_one]
    exact Measure.map_id

variable {P : Chart A D} {T : Type*} [MeasurableSpace T] {Q : Chart A T} {η : Measure T}

def pull (P : Chart A D) (f : D → ℝ) (a : A) := P.jac a * f (P.atSite a)

theorem pull_integral (h : Represents P μ ν) {f : D → ℝ} (hf : Integrable f ν) :
    Integrable (pull P f) μ ∧ (∫ a, pull P f a ∂μ) = ∫ x, f x ∂ν := by
  rw [← h.law] at hf ⊢
  have hfin : ∀ᵐ a ∂μ, ENNReal.ofReal (P.jac a) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi := (integrable_map_measure hf.aestronglyMeasurable h.site.aemeasurable).mp hf
  constructor
  · have hs := (integrable_withDensity_iff_integrable_smul'
      h.weight.ennreal_ofReal hfin).mp hi
    simpa only [pull, Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofReal (h.sign _)] using hs
  · rw [integral_map h.site.aemeasurable hf.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul h.weight.ennreal_ofReal hfin]
    simp only [pull, smul_eq_mul, ENNReal.toReal_ofReal (h.sign _)]

/-- The product bound includes changes of the Jacobian, sampling window
and local observable. All evaluations in the radius are on chart Q. -/
def densityError (Q : Chart A D) (g w : D → ℝ) (J W R : A → ℝ) (a : A) :=
  let y := Q.atSite a
  cross (Q.jac a) (g y * w y) (J a) (cross (g y) (w y) (R a) (W a))

theorem chart_gap {f v : D → ℝ} {g w : T → ℝ} {J W R : A → ℝ}
    (hP : Represents P μ ν) (hQ : Represents Q μ η)
    (hf : Integrable (fun x => f x * v x) ν)
    (hg : Integrable (fun y => g y * w y) η)
    (hr : Integrable (densityError Q g w J W R) μ)
    (hJ : ∀ᵐ a ∂μ, Gap (P.jac a) (Q.jac a) (J a))
    (hW : ∀ᵐ a ∂μ, Gap (v (P.atSite a)) (w (Q.atSite a)) (W a))
    (hR : ∀ᵐ a ∂μ, Gap (f (P.atSite a)) (g (Q.atSite a)) (R a)) :
    Gap (∫ x, f x * v x ∂ν) (∫ y, g y * w y ∂η) (∫ a, densityError Q g w J W R a ∂μ) := by
  obtain ⟨hi, ei⟩ := pull_integral hP hf
  obtain ⟨hj, ej⟩ := pull_integral hQ hg
  rw [← ei, ← ej]
  refine integral_gap hi hj hr ?_
  filter_upwards [hJ,hW,hR] with a j t r using j.mul (r.mul t)

end Measures

section Cells

/-- Primitive tolerances for one cell evaluation. Phase disagreement can
be priced as a jump in the 0/1 solid flag. Spatial gradients and heat
fluxes are separate inputs, not inferred from pointwise velocity data. -/
structure CellTol (I : Type*) where
  rho : I → ℝ
  energy : I → ℝ
  velocity : I → Vec
  transfer : I → I → Vec
  tau : I → Mat
  grad : I → Mat
  flag : I → ℝ
  pressure : I → ℝ
  flux : I → Vec

variable {C E D I : Type*} [MeasurableSpace E] [MeasurableSpace D]

def gate (p : Flow C E I) (c : C) (i : I) (b : Bool) : ℝ :=
  if p.solid c i = b then 1 else 0

structure CellBounds (p : Flow C E I) (q : Flow C D I) (c : C) (x y : X) (d : CellTol I) : Prop where
  rho : ∀ i, Gap ((p.field c i).ρ x) ((q.field c i).ρ y) (d.rho i)
  energy : ∀ i, Gap ((p.field c i).e x) ((q.field c i).e y) (d.energy i)
  velocity : ∀ i j, Gap ((p.field c i).v x j) ((q.field c i).v y j) (d.velocity i j)
  transfer : ∀ i l j, Gap (p.transfer c x i l j) (q.transfer c y i l j) (d.transfer i l j)
  tau : ∀ i j k, Gap ((p.field c i).τ x j k) ((q.field c i).τ y j k) (d.tau i j k)
  grad : ∀ i j k, Gap ((p.field c i).grad x j k) ((q.field c i).grad y j k) (d.grad i j k)
  flag : ∀ i b, Gap (gate p c i b) (gate q c i b) (d.flag i)
  pressure : ∀ i, Gap ((p.field c i).pressure x) ((q.field c i).pressure y) (d.pressure i)
  flux : ∀ i j, Gap ((p.field c i).q x j) ((q.field c i).q y j) (d.flux i j)

variable {p : Flow C E I} {q : Flow C D I} {c : C} {x y : X} {d : CellTol I}

theorem exact_gate (i : I) (h : p.solid c i = q.solid c i) (b : Bool) :
    Gap (gate p c i b) (gate q c i b) 0 := by
  rw [gate, gate, h]
  exact exact_value _

theorem unknown_gate (p : Flow C E I) (q : Flow C D I) (c : C) (i : I) (b : Bool) :
    Gap (gate p c i b) (gate q c i b) 1 := by
  unfold Gap gate
  split_ifs <;> norm_num

def shearError (q : Flow C E I) (c : C) (y : X) (d : CellTol I) (i : I) :=
  ∑ j, ∑ k, cross ((q.field c i).τ y j k) ((q.field c i).grad y j k)
    (d.tau i j k) (d.grad i j k)

theorem local_shear (h : CellBounds p q c x y d) (i : I) :
    Gap ((p.field c i).viscous x) ((q.field c i).viscous y) (shearError q c y d i) := by
  unfold Bulk.Field.viscous contract shearError
  exact sum_gap univ fun j => sum_gap univ fun k => (h.tau i j k).mul (h.grad i j k)

def currentError (q : Flow C E I) (c : C) (y : X) (d : CellTol I) (i : I) (k : Slot) : ℝ :=
  let b := q.field c i
  Fin.cases (cross (b.ρ y) (b.e y) (d.rho i) (d.energy i))
    (fun j => cross (b.ρ y * b.v y j) (b.e y)
      (cross (b.ρ y) (b.v y j) (d.rho i) (d.velocity i j)) (d.energy i) + d.flux i j) k

theorem local_current (h : CellBounds p q c x y d) (i : I) (k : Slot) :
    Gap ((p.field c i).thermal k x) ((q.field c i).thermal k y) (currentError q c y d i k) := by
  cases k using Fin.cases with
  | zero =>
    simpa [Bulk.Field.thermal, Bulk.Field.mass, currentError] using (h.rho i).mul (h.energy i)
  | succ j =>
    simpa [Bulk.Field.thermal, Bulk.Field.mass, currentError] using
      (((h.rho i).mul (h.velocity i j)).mul (h.energy i)).add (h.flux i j)

def compError (q : Flow C E I) (c : C) (y : X) (d : CellTol I) (i : I) :=
  cross (-(q.field c i).pressure y) (trace ((q.field c i).grad y))
    (d.pressure i) (∑ j, d.grad i j j)

theorem local_compression (h : CellBounds p q c x y d) (i : I) :
    Gap ((p.field c i).compression x) ((q.field c i).compression y) (compError q c y d i) := by
  unfold Bulk.Field.compression compError trace
  exact (h.pressure i).neg.mul (sum_gap univ fun j => h.grad i j j)

variable [Fintype I]

def viscError (q : Flow C E I) (c : C) (y : X) (d : CellTol I) (b : Bool) :=
  ∑ i, cross (gate q c i b) ((q.field c i).viscous y) (d.flag i) (shearError q c y d i)

theorem visc_mask (p : Flow C E I) (c : C) (x : X) (b : Bool) :
    p.visc b c x = ∑ i, gate p c i b * (p.field c i).viscous x := by
  simp [Flow.visc, General.loss, gate, ite_mul, Bulk.Point.viscous, Flow.atPoint]

theorem local_visc (h : CellBounds p q c x y d) (b : Bool) :
    Gap (p.visc b c x) (q.visc b c y) (viscError q c y d b) := by
  rw [visc_mask, visc_mask, viscError]
  exact sum_gap univ fun i => (h.flag i b).mul (local_shear h i)

/-- Ordered pairs occur twice in the definition of drag heat. -/
def dragError (q : Flow C E I) (c : C) (y : X) (d : CellTol I) :=
  (∑ i, ∑ l, ∑ j, cross ((q.field c l).v y j - (q.field c i).v y j)
    (q.transfer c y i l j) (d.velocity l j + d.velocity i j) (d.transfer i l j)) / 2

theorem local_drag (h : CellBounds p q c x y d) :
    Gap (p.drag c x) (q.drag c y) (dragError q c y d) := by
  simp only [Flow.drag, dragAt, workAt, Flow.atPoint, Bulk.Point.velocity, dragError]
  exact (sum_gap univ fun i => sum_gap univ fun l => sum_gap univ fun j =>
    ((h.velocity l j).sub (h.velocity i j)).mul (h.transfer i l j)).half

inductive BodyIndex where
  | drag
  | visc (solid : Bool)
  | compression
  | current (k : Slot)

def bodyValue (p : Flow C E I) (k : BodyIndex) (c : C) : Scalar :=
  match k with
  | .drag => p.drag c
  | .visc b => p.visc b c
  | .compression => p.compression c
  | .current j => p.sumCurrent Bulk.Field.thermal c j

def bodyWeight (φ : Scalar) (k : BodyIndex) : Scalar :=
  match k with
  | .current j => dx j φ
  | _ => φ

def bodyError (q : Flow C E I) (c : C) (y : X) (d : CellTol I) (k : BodyIndex) :=
  match k with
  | .drag => dragError q c y d
  | .visc b => viscError q c y d b
  | .compression => ∑ i, compError q c y d i
  | .current j => ∑ i, currentError q c y d i j

theorem local_body (h : CellBounds p q c x y d) (k : BodyIndex) :
    Gap (bodyValue p k c x) (bodyValue q k c y) (bodyError q c y d k) := by
  cases k with
  | drag => exact local_drag h
  | visc b => exact local_visc h b
  | compression =>
    simp only [bodyValue, bodyError, Flow.compression, Flow.atPoint, Bulk.Point.compression]
    exact sum_gap univ fun i => local_compression h i
  | current j =>
    simp only [bodyValue, bodyError, Flow.sumCurrent]
    exact sum_gap univ fun i => local_current h i j

theorem body_finite {φ : Scalar} (hr : RegularCurrents p) (ht : Test p.geo.zone φ)
    (h : FiniteHeat p φ) (k : BodyIndex) :
    p.geo.bulkOK (bodyWeight φ k) (bodyValue p k) := by
  cases k with
  | drag => exact h.drag
  | visc b => exact h.visc b
  | compression => exact h.compression
  | current j =>
    intro c
    exact (((sum_smooth p hr.thermal c j).continuous.mul (dx_cont ht.smooth j)).integrable_of_hasCompactSupport
      (μ := volume) (ht.compact.fderiv_apply ℝ _).mul_left).restrict

end Cells

section Interfaces

/-- Wave-only inputs and the material friction coefficient are extended
by zero. A mode change has to be priced in these input bounds. -/
def wavePart (p : Face.Pair) (u : ℝ) : ℝ :=
  match p.mode with
  | .wave _ => u
  | _ => 0

def cold (p : Face.Pair) : ℝ :=
  match p.mode with
  | .wave E => E p.plus.density p.minus.entropy
  | _ => 0

def friction (p : Face.Pair) : ℝ :=
  match p.mode with
  | .material k _ _ _ => k
  | _ => 0

def throughMass (p : Face.Pair) := p.minus.massFlux p.normal p.speed
def jump (p : Face.Pair) : Vec := p.plus.velocity - p.minus.velocity

theorem shock_product (p : Face.Pair) :
    p.shock = throughMass p * (wavePart p p.plus.thermal - cold p) := by
  cases h : p.mode <;> simp [Face.Pair.shock, h, throughMass, wavePart, cold]

theorem press_product (p : Face.Pair) :
    p.compression = throughMass p * (cold p - wavePart p p.minus.thermal) := by
  cases h : p.mode <;> simp [Face.Pair.compression, h, throughMass, wavePart, cold]

theorem slip_product (p : Face.Pair) :
    p.slip = friction p * (∑ j, jump p j * jump p j) := by
  cases h : p.mode <;> simp [Face.Pair.slip, h, friction, jump, Face.dot]

/-- Valid on the indicated density and entropy intervals only. The final
term allows different caloric laws at the same computed trace. -/
theorem caloric_bound {p q : Face.Pair} {F G : ℝ → ℝ → ℝ} {r s L M e : ℝ}
    (hp : p.mode = .wave F) (hq : q.mode = .wave G)
    (hr : Gap p.plus.density q.plus.density r) (hs : Gap p.minus.entropy q.minus.entropy s)
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hlip : ∀ u v, Gap u q.plus.density r → Gap v q.minus.entropy s →
      |F u v - F q.plus.density q.minus.entropy| ≤
        L * |u-q.plus.density| + M * |v-q.minus.entropy|)
    (he : Gap (F q.plus.density q.minus.entropy) (G q.plus.density q.minus.entropy) e) :
    Gap (cold p) (cold q) (L*r+M*s+e) := by
  simp only [cold, hp, hq]
  refine Gap.chain ?_ he
  exact (hlip _ _ hr hs).trans (add_le_add
    (mul_le_mul_of_nonneg_left hr hL) (mul_le_mul_of_nonneg_left hs hM))

/-- Includes a wave appearing or disappearing on part of a measured sheet. -/
theorem mode_bound (p q : Face.Pair) {x y e : ℝ} (h : Gap x y e) :
    Gap (wavePart p x) (wavePart q y)
      (e + |wavePart p 1 - wavePart q 1| * |y|) := by
  have he := h.nonnegative
  have hx : |x| ≤ e + |y| := sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub x y).trans h)
  cases hp : p.mode <;> cases hq : q.mode <;>
    simp [Gap, wavePart, hp, hq] <;> first | exact h | exact he | exact hx

structure TraceTol where
  rho : ℝ
  left : Vec
  right : Vec
  normal : Vec
  speed : ℝ
  upstream : ℝ
  downstream : ℝ
  isentrope : ℝ
  friction : ℝ

structure TraceBounds (p q : Face.Pair) (d : TraceTol) : Prop where
  rho : Gap p.minus.density q.minus.density d.rho
  left : ∀ j, Gap (p.minus.velocity j) (q.minus.velocity j) (d.left j)
  right : ∀ j, Gap (p.plus.velocity j) (q.plus.velocity j) (d.right j)
  normal : ∀ j, Gap (p.normal j) (q.normal j) (d.normal j)
  speed : Gap p.speed q.speed d.speed
  upstream : Gap (wavePart p p.minus.thermal) (wavePart q q.minus.thermal) d.upstream
  downstream : Gap (wavePart p p.plus.thermal) (wavePart q q.plus.thermal) d.downstream
  isentrope : Gap (cold p) (cold q) d.isentrope
  coefficient : Gap (friction p) (friction q) d.friction

variable {p q : Face.Pair} {d : TraceTol}

def massError (q : Face.Pair) (d : TraceTol) :=
  cross q.minus.density (Face.dot q.minus.velocity q.normal - q.speed) d.rho
    ((∑ j, cross (q.minus.velocity j) (q.normal j) (d.left j) (d.normal j)) + d.speed)

theorem mass_bound (h : TraceBounds p q d) :
    Gap (throughMass p) (throughMass q) (massError q d) := by
  unfold throughMass Face.Trace.massFlux Face.dot massError
  exact h.rho.mul ((sum_gap univ fun j => (h.left j).mul (h.normal j)).sub h.speed)

def shockError (q : Face.Pair) (d : TraceTol) :=
  cross (throughMass q) (wavePart q q.plus.thermal - cold q)
    (massError q d) (d.downstream + d.isentrope)

def pressError (q : Face.Pair) (d : TraceTol) :=
  cross (throughMass q) (cold q - wavePart q q.minus.thermal)
    (massError q d) (d.isentrope + d.upstream)

def slipError (q : Face.Pair) (d : TraceTol) :=
  cross (friction q) (∑ j, jump q j * jump q j) d.friction
    (∑ j, cross (jump q j) (jump q j) (d.right j + d.left j) (d.right j + d.left j))

theorem local_shock (h : TraceBounds p q d) : Gap p.shock q.shock (shockError q d) := by
  rw [shock_product, shock_product]
  exact (mass_bound h).mul (h.downstream.sub h.isentrope)

theorem local_press (h : TraceBounds p q d) :
    Gap p.compression q.compression (pressError q d) := by
  rw [press_product, press_product]
  exact (mass_bound h).mul (h.isentrope.sub h.upstream)

theorem local_slip (h : TraceBounds p q d) : Gap p.slip q.slip (slipError q d) := by
  rw [slip_product, slip_product, slipError]
  refine h.coefficient.mul (sum_gap univ fun j => ?_)
  have hs : Gap (jump p j) (jump q j) (d.right j + d.left j) :=
    (h.right j).sub (h.left j)
  exact hs.mul hs

inductive SheetIndex where
  | shock
  | slip
  | press

variable {C E I : Type*} [MeasurableSpace E] [Fintype I]

def sheetValue (a : Flow C E I) (k : SheetIndex) : E → ℝ :=
  match k with
  | .shock => a.shock
  | .slip => a.slip
  | .press => a.press

def sheetError (a : Flow C E I) (t : E) (v : I → TraceTol) (k : SheetIndex) :=
  match k with
  | .shock => ∑ i, shockError (a.face t i) (v i)
  | .slip => ∑ i, slipError (a.face t i) (v i)
  | .press => ∑ i, pressError (a.face t i) (v i)

theorem local_sheet {D : Type*} [MeasurableSpace D] {a : Flow C E I} {b : Flow C D I}
    {s : E} {t : D} {v : I → TraceTol}
    (h : ∀ i, TraceBounds (a.face s i) (b.face t i) (v i)) (k : SheetIndex) :
    Gap (sheetValue a k s) (sheetValue b k t) (sheetError b t v k) := by
  cases k <;> simp only [sheetValue, sheetError, Flow.shock, Flow.slip, Flow.press]
  · exact sum_gap univ fun i => local_shock (h i)
  · exact sum_gap univ fun i => local_slip (h i)
  · exact sum_gap univ fun i => local_press (h i)

theorem sheet_finite {a : Flow C E I} {φ : Scalar} (h : FiniteHeat a φ) (k : SheetIndex) :
    a.geo.areaOK φ (sheetValue a k) := by
  cases k with
  | shock => exact h.shock
  | slip => exact h.slip
  | press => exact h.press

end Interfaces

section Sampling

structure Samples (C A B : Type*) [MeasurableSpace A] [MeasurableSpace B] where
  cell : C → Measure A
  face : Measure B

structure Coordinates (C E A B : Type*) where
  cell : C → Chart A X
  face : Chart B E

structure Tol (C I A B : Type*) where
  cell : C → A → CellTol I
  cellJac : C → A → ℝ
  cellTest : BodyIndex → C → A → ℝ
  face : B → I → TraceTol
  faceJac : B → ℝ
  faceTest : B → ℝ

variable {C E D I A B : Type*} [MeasurableSpace E] [MeasurableSpace D]
  [MeasurableSpace A] [MeasurableSpace B]

structure RepresentsFlow (μ : Samples C A B) (P : Coordinates C E A B) (p : Flow C E I) : Prop where
  cell : ∀ c, Represents (P.cell c) (μ.cell c) (volume.restrict (p.geo.cell c))
  face : Represents P.face μ.face p.geo.surface

/-- One choice for any two measurable partitions is to use indicators
in the same ambient volume measure and parametrize the sheets separately. -/
def maskCells (p : Flow C E I) (t : Chart B E) : Coordinates C E X B :=
  ⟨fun c => masked (p.geo.cell c), t⟩

theorem mask_represents (p : Flow C E I) {t : Chart B E} {ν : Measure B}
    (h : ∀ c, MeasurableSet (p.geo.cell c)) (f : Represents t ν p.geo.surface) :
    RepresentsFlow ⟨fun _ => volume, ν⟩ (maskCells p t) p :=
  ⟨fun c => mask_law volume (h c), f⟩

/-- The two interface parameter spaces E and D may differ. Only the
common sample spaces A and B are used for comparisons. -/
structure Inputs (μ : Samples C A B) (P : Coordinates C E A B) (Q : Coordinates C D A B)
    (p : Flow C E I) (q : Flow C D I) (φ ψ : Scalar) (d : Tol C I A B) : Prop where
  exactChart : RepresentsFlow μ P p
  centerChart : RepresentsFlow μ Q q
  cell : ∀ c, ∀ᵐ a ∂μ.cell c, CellBounds p q c
    ((P.cell c).atSite a) ((Q.cell c).atSite a) (d.cell c a)
  cellJac : ∀ c, ∀ᵐ a ∂μ.cell c, Gap ((P.cell c).jac a) ((Q.cell c).jac a) (d.cellJac c a)
  cellTest : ∀ k c, ∀ᵐ a ∂μ.cell c, Gap (bodyWeight φ k ((P.cell c).atSite a))
    (bodyWeight ψ k ((Q.cell c).atSite a)) (d.cellTest k c a)
  face : ∀ᵐ b ∂μ.face, ∀ i, TraceBounds
    (p.face (P.face.atSite b) i) (q.face (Q.face.atSite b) i) (d.face b i)
  faceJac : ∀ᵐ b ∂μ.face, Gap (P.face.jac b) (Q.face.jac b) (d.faceJac b)
  faceTest : ∀ᵐ b ∂μ.face, Gap (φ (p.geo.point (P.face.atSite b)))
    (ψ (q.geo.point (Q.face.atSite b))) (d.faceTest b)

variable [Fintype I]

/-- A numerical field only needs integrable tested data. Its PDE residuals
and consistency of its energy ledger are not constrained. -/
structure Readable (q : Flow C D I) (ψ : Scalar) : Prop where
  body : ∀ k, q.geo.bulkOK (bodyWeight ψ k) (bodyValue q k)
  sheet : ∀ k, q.geo.areaOK ψ (sheetValue q k)

theorem readable_of_regular {p : Flow C E I} {φ : Scalar} (hr : RegularCurrents p)
    (ht : Test p.geo.zone φ) (hf : FiniteHeat p φ) : Readable p φ :=
  ⟨body_finite hr ht hf, sheet_finite hf⟩

def cellCharge (q : Flow C D I) (ψ : Scalar) (Q : Coordinates C D A B)
    (d : Tol C I A B) (k : BodyIndex) (c : C) :=
  densityError (Q.cell c) (bodyValue q k c) (bodyWeight ψ k) (d.cellJac c) (d.cellTest k c)
    (fun a => bodyError q c ((Q.cell c).atSite a) (d.cell c a) k)

def sheetCharge (q : Flow C D I) (ψ : Scalar) (Q : Coordinates C D A B)
    (d : Tol C I A B) (k : SheetIndex) :=
  densityError Q.face (sheetValue q k) (fun s => ψ (q.geo.point s)) d.faceJac d.faceTest
    (fun b => sheetError q (Q.face.atSite b) (d.face b) k)

structure Payable (μ : Samples C A B) (Q : Coordinates C D A B)
    (q : Flow C D I) (ψ : Scalar) (d : Tol C I A B) : Prop where
  cell : ∀ k c, Integrable (cellCharge q ψ Q d k c) (μ.cell c)
  sheet : ∀ k, Integrable (sheetCharge q ψ Q d k) μ.face

structure Budget where
  body : BodyIndex → ℝ
  sheet : SheetIndex → ℝ

variable [Fintype C]

def budget (μ : Samples C A B) (Q : Coordinates C D A B)
    (q : Flow C D I) (ψ : Scalar) (d : Tol C I A B) : Budget where
  body k := ∑ c, ∫ a, cellCharge q ψ Q d k c a ∂μ.cell c
  sheet k := ∫ b, sheetCharge q ψ Q d k b ∂μ.face

def testedBody (p : Flow C E I) (φ : Scalar) (k : BodyIndex) :=
  p.geo.body (bodyWeight φ k) (bodyValue p k)

def testedSheet (p : Flow C E I) (φ : Scalar) (k : SheetIndex) :=
  p.geo.sheet φ (sheetValue p k)

structure Channels (p : Flow C E I) (q : Flow C D I) (φ ψ : Scalar) (r : Budget) : Prop where
  body : ∀ k, Gap (testedBody p φ k) (testedBody q ψ k) (r.body k)
  sheet : ∀ k, Gap (testedSheet p φ k) (testedSheet q ψ k) (r.sheet k)

/-- The radius is evaluable on q with its own charts. The target p
is used in the hypotheses and in the containment conclusion only. -/
theorem integrated {μ : Samples C A B} {P : Coordinates C E A B} {Q : Coordinates C D A B}
    {p : Flow C E I} {q : Flow C D I} {φ ψ : Scalar} {d : Tol C I A B}
    (h : Inputs μ P Q p q φ ψ d) (hp : Readable p φ) (hq : Readable q ψ)
    (hi : Payable μ Q q ψ d) :
    Channels p q φ ψ (budget μ Q q ψ d) := by
  constructor
  · intro k
    unfold testedBody Geometry.body budget
    refine sum_gap univ fun c => chart_gap (h.exactChart.cell c) (h.centerChart.cell c)
      (hp.body k c) (hq.body k c) (hi.cell k c) (h.cellJac c) (h.cellTest k c) ?_
    filter_upwards [h.cell c] with a ha using local_body ha k
  · intro k
    refine chart_gap h.exactChart.face h.centerChart.face (hp.sheet k) (hq.sheet k)
      (hi.sheet k) h.faceJac h.faceTest ?_
    filter_upwards [h.face] with b hb using local_sheet hb k

end Sampling

section Ledger

/-- The sixth entry is minus the temporal accumulation, kept separate
from the three numerical readouts until after the balance test. -/
def components {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I]
    (p : Flow C E I) (φ : Scalar) : Fin 6 → ℝ :=
  ![testedSheet p φ .shock, testedBody p φ .drag,
    testedBody p φ (.visc false), testedBody p φ (.visc true),
    testedSheet p φ .slip, -p.growth φ]

def net {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I]
    (p : Flow C E I) (φ : Scalar) := p.outflow φ - p.reversible φ

def assemble (x : Fin 6 → ℝ) (d : Readouts) : Fin 8 → ℝ :=
  ![x 0, x 1, x 2, x 3, x 4, d.space + x 5, d.time - d.space, d.stopped - d.time]

def Budget.six (r : Budget) : Fin 6 → ℝ :=
  ![r.sheet .shock, r.body .drag, r.body (.visc false), r.body (.visc true),
    r.sheet .slip, r.body (.current 0)]

def Budget.net (r : Budget) : ℝ :=
  (∑ j : Axis, r.body (.current j.succ)) + (r.body .compression + r.sheet .press)

def Budget.eight (r : Budget) (e : Readouts) : Fin 8 → ℝ :=
  ![r.six 0, r.six 1, r.six 2, r.six 3, r.six 4,
    e.space + r.six 5, e.time + e.space, e.stopped + e.time]

structure ReadingBounds (d a e : Readouts) : Prop where
  space : Gap d.space a.space e.space
  time : Gap d.time a.time e.time
  stopped : Gap d.stopped a.stopped e.stopped

theorem reading_exact (d : Readouts) : ReadingBounds d d ⟨0,0,0⟩ :=
  ⟨exact_value _, exact_value _, exact_value _⟩

theorem assemble_total (x : Fin 6 → ℝ) (d : Readouts) :
    (∑ i, assemble x d i) = d.stopped + ∑ j, x j := by
  simp [assemble, Fin.sum_univ_succ]
  ring

variable {C E D I : Type*} [MeasurableSpace E] [MeasurableSpace D] [Fintype C] [Fintype I]
  {p : Flow C E I} {q : Flow C D I} {φ ψ : Scalar} {r : Budget} {d a e : Readouts}

theorem assemble_flow (p : Flow C E I) (φ : Scalar) (d : Readouts) :
    p.eight φ d = assemble (components p φ) d := by
  funext i
  fin_cases i <;> rfl

theorem component_balance (h : Solution p) (t : Test p.geo.zone φ) (u : FiniteHeat p φ) :
    (∑ i, components p φ i) = net p φ := by
  have v := eight_balance h t u ⟨0,0,0⟩
  rw [assemble_flow, assemble_total, add_sub_assoc] at v
  exact add_left_cancel v

theorem component_sign (h : Solution p) (n : ∀ x, 0 ≤ φ x) (i : Fin 6) (hi : i.val < 5) :
    0 ≤ components p φ i := by
  have v := physical_sign h n (⟨0,0,0⟩ : Readouts) (⟨i.val, by omega⟩ : Fin 8) hi
  rw [assemble_flow] at v
  fin_cases i <;> first | exact v | contradiction

namespace Channels

theorem component (h : Channels p q φ ψ r) (i : Fin 6) :
    Gap (components p φ i) (components q ψ i) (r.six i) := by
  fin_cases i
  · exact h.sheet .shock
  · exact h.body .drag
  · exact h.body (.visc false)
  · exact h.body (.visc true)
  · exact h.sheet .slip
  · change Gap (- -testedBody p φ (.current 0)) (- -testedBody q ψ (.current 0)) _
    rw [neg_neg, neg_neg]
    exact h.body (.current 0)

theorem boundary (h : Channels p q φ ψ r) :
    Gap (net p φ) (net q ψ) r.net := by
  unfold net Flow.outflow Flow.reversible Budget.net
  have term (j : Axis) : Gap (p.term φ j.succ) (q.term ψ j.succ) (r.body (.current j.succ)) :=
    (h.body (.current j.succ)).neg
  exact (sum_gap univ term).sub ((h.body .compression).add (h.sheet .press))

theorem eight (h : Channels p q φ ψ r) (u : ReadingBounds d a e) (i : Fin 8) :
    Gap (p.eight φ d i) (q.eight ψ a i) (r.eight e i) := by
  rw [assemble_flow, assemble_flow]
  fin_cases i
  · exact h.component 0
  · exact h.component 1
  · exact h.component 2
  · exact h.component 3
  · exact h.component 4
  · exact u.space.add (h.component 5)
  · exact u.time.sub u.space
  · exact u.stopped.sub u.time

/-- In the total, intermediate readouts cancel exactly. Neither their
uncertainty nor an assumed balance on the numerical flow is needed. -/
theorem total (h : Channels p q φ ψ r) (u : ReadingBounds d a e) :
    Gap (∑ i, p.eight φ d i) (∑ i, q.eight ψ a i) (e.stopped + ∑ j, r.six j) := by
  rw [assemble_flow, assemble_flow, assemble_total, assemble_total]
  exact u.stopped.add (sum_gap univ h.component)

end Channels

def imbalance (q : Flow C D I) (ψ : Scalar) := net q ψ - ∑ j, components q ψ j

theorem imbalance_eq (q : Flow C D I) (ψ : Scalar) (a : Readouts) :
    imbalance q ψ = a.stopped + q.outflow ψ - q.reversible ψ - ∑ i, q.eight ψ a i := by
  rw [assemble_flow, assemble_total, imbalance, net]
  ring

theorem consistency (h : Channels p q φ ψ r) (hp : Solution p) (ht : Test p.geo.zone φ)
    (hf : FiniteHeat p φ) : |imbalance q ψ| ≤ r.net + ∑ j, r.six j := by
  have b := h.boundary.symm
  rw [← component_balance hp ht hf] at b
  exact b.chain (sum_gap univ h.component)

/-- Whole ledger from primitives with arbitrary cell and face parameter spaces. -/
theorem certify {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Samples C A B} {P : Coordinates C E A B} {Q : Coordinates C D A B} {δ : Tol C I A B}
    (h : Inputs μ P Q p q φ ψ δ) (hp : Solution p) (ht : Test p.geo.zone φ)
    (hf : FiniteHeat p φ) (hq : Readable q ψ) (hi : Payable μ Q q ψ δ)
    (u : ReadingBounds d a e) :
    let b := budget μ Q q ψ δ
    (∀ i, Gap (p.eight φ d i) (q.eight ψ a i) (b.eight e i)) ∧
    (∑ i, p.eight φ d i) = d.stopped + p.outflow φ - p.reversible φ ∧
    Gap (∑ i, p.eight φ d i) (∑ i, q.eight ψ a i) (e.stopped + ∑ j, b.six j) ∧
    Gap (∑ i, p.eight φ d i) (a.stopped + net q ψ) (e.stopped + b.net) ∧
    |imbalance q ψ| ≤ b.net + ∑ j, b.six j := by
  have ch := integrated h (readable_of_regular hp.regular ht hf) hq hi
  refine ⟨ch.eight u, eight_balance hp ht hf d, ch.total u, ?_, consistency ch hp ht hf⟩
  rw [assemble_flow, assemble_total, component_balance hp ht hf]
  exact u.stopped.add ch.boundary

end Ledger

namespace Graph
open Impact.Atlas (Graph ins face side offset level)
open General.MovingGraph (geometry slope jac sideSign)
open MeasureTheory

/-- Samples use signed vertical offset, not signed normal distance. -/
def samples : Samples Bool (ℝ × Vec) Vec where
  cell c := volume.restrict {z : ℝ × Vec | 0 < sideSign c * z.1}
  face := volume

def coords (g : Impact.Atlas.Graph) : Coordinates Bool Vec (ℝ × Vec) Vec where
  cell _ := ⟨fun z => offset g z.2 z.1, fun _ => 1⟩
  face := ⟨id, jac g⟩

variable (g h : Impact.Atlas.Graph)

def shear (z : ℝ × Vec) := (g.height z.2 + z.1, z.2)

/-- Fubini and translation invariance suffice even on an unbounded graph. -/
theorem shear_preserving : MeasurePreserving (shear g) := by
  have hm : Measurable (shear g) :=
    ((g.smooth.continuous.comp continuous_snd).add continuous_fst).measurable.prodMk measurable_snd
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  change (volume.prod volume) _ = (volume.prod volume) s
  rw [Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun y => ?_
  have pre : MeasurableSet ((fun x : ℝ => (x,y)) ⁻¹' s) :=
    (measurable_id.prodMk measurable_const) hs
  exact (measurePreserving_add_left volume (g.height y)).measure_preimage pre.nullMeasurableSet

theorem offset_preserving :
    MeasurePreserving (fun z : ℝ × Vec => offset g z.2 z.1) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Slot => ℝ) g.n).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Slot => ℝ) g.n).symm _
  exact he.comp (shear_preserving g)

theorem half_preserving (c : Bool) :
    MeasurePreserving ((coords g).cell c).atSite (samples.cell c)
      (volume.restrict ((geometry g).cell c)) := by
  have hp := (offset_preserving g).restrict_preimage
    (MovingGraph.cells_open g c).measurableSet
  have e : (fun z : ℝ × Vec => offset g z.2 z.1) ⁻¹' ((geometry g).cell c) =
      {z : ℝ × Vec | 0 < sideSign c * z.1} := by
    ext z
    simp only [Set.mem_preimage, geometry, side, Set.mem_setOf_eq, Impact.Atlas.level_offset]
  rw [e] at hp
  exact hp

theorem represents {I : Type*} {p : Flow Bool Vec I} (hp : p.geo = geometry g) :
    RepresentsFlow samples (coords g) p := by
  constructor
  · intro c
    rw [hp]
    have h := half_preserving g c
    refine ⟨h.measurable, measurable_const, fun _ => zero_le_one, ?_⟩
    change Measure.map _ ((samples.cell c).withDensity (fun _ => ENNReal.ofReal 1)) = _
    simp only [ENNReal.ofReal_one]
    rw [show (fun _ : ℝ × Vec => (1 : ENNReal)) = 1 from rfl, withDensity_one]
    exact h.map_eq
  · rw [hp]
    refine ⟨measurable_id, ?_, fun _ => Real.sqrt_nonneg _, ?_⟩
    · exact (continuous_finset_sum _ (fun (j : Axis) _ =>
        (MovingGraph.slope_cont g j.succ).pow 2)).sqrt.measurable
    · exact Measure.map_id

theorem offset_distance (hn : g.n = h.n) (y : Vec) (t : ℝ) :
    dist (offset g y t) (offset h y t) = |g.height y - h.height y| := by
  unfold offset
  rw [hn]
  apply le_antisymm
  · refine (dist_pi_le_iff (abs_nonneg _)).mpr fun i => ?_
    by_cases hi : i = h.n
    · rw [hi, Impact.Atlas.ins_self, Impact.Atlas.ins_self, Real.dist_eq]
      simp
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [Impact.Atlas.ins_other, Impact.Atlas.ins_other, dist_self]
    exact abs_nonneg _
  · have d := dist_le_pi_dist (ins h.n (g.height y + t) y) (ins h.n (h.height y + t) y) h.n
    simpa only [Impact.Atlas.ins_self, Real.dist_eq, add_sub_add_right_eq_sub] using d

theorem face_distance (hn : g.n = h.n) (y : Vec) :
    dist (face g y) (face h y) = |g.height y - h.height y| := by
  simpa only [Impact.Atlas.offset_zero] using offset_distance g h hn y 0

theorem area_lower (hg : g.n ≠ 0) (y : Vec) : 1 ≤ jac g y := by
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hg
  refine le_of_sq_le_sq ?_ (MovingGraph.jac_pos g hg y).le
  rw [MovingGraph.jac_sq]
  have v := single_le_sum (s := univ) (f := fun j : Axis => (slope g j.succ y)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  exact le_trans (le_of_eq (by dsimp only; rw [hi, MovingGraph.slope, Impact.Atlas.transverse])) v

/-- Spatial slopes alone enter the area density. -/
def areaError (r : X) := Real.sqrt (∑ j : Axis, (r j.succ)^2)

theorem area_bound {y : Vec} {r : X}
    (hs : ∀ j, Gap (slope g j y) (slope h j y) (r j)) :
    Gap (jac g y) (jac h y) (areaError r) := by
  have ip : (∑ j : Axis, slope g j.succ y * slope h j.succ y) ≤ jac g y * jac h y := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, MovingGraph.jac_sq, MovingGraph.jac_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have v : (∑ j : Axis, (slope g j.succ y - slope h j.succ y)^2) ≤
      ∑ j : Axis, (r j.succ)^2 :=
    sum_le_sum fun j _ => sq_le_sq' (abs_le.mp (hs j.succ)).1 (abs_le.mp (hs j.succ)).2
  unfold Gap areaError
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [sq_abs, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  refine le_trans ?_ v
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum,
    ← MovingGraph.jac_sq]
  linarith only [ip]

/-- Error of a normal component or signed speed. The lower bound on
the exact denominator removes any exact surface quantity from the RHS. -/
theorem quotient_bound {a b u v d e : ℝ} (ha : 1 ≤ a) (hb : 0 < b)
    (h : Gap a b e) (hz : Gap u v d) :
    Gap (u / a) (v / b) (d + |v / b| * e) := by
  have hp : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have eq : u / a - v / b = ((u-v) - (v/b)*(a-b)) / a := by
    rw [eq_div_iff hp.ne', sub_mul, div_mul_cancel₀ _ hp.ne',
      mul_sub, div_mul_cancel₀ _ hb.ne']
    ring
  rw [Gap, eq, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have h₁ : |(u-v) - (v/b)*(a-b)| ≤ d + |v/b| * e := by
    rw [sub_eq_add_neg (u-v)]
    refine (abs_add_le _ _).trans (add_le_add hz ?_)
    rw [abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  exact h₁.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h₁) ha)

def normalized (g : Impact.Atlas.Graph) (y : Vec) (r : X) (j : Slot) :=
  r j + |slope g j y / jac g y| * areaError r

theorem normal_bound (hg : g.n ≠ 0) (hh : h.n ≠ 0) {y : Vec} {r : X}
    (hs : ∀ j, Gap (slope g j y) (slope h j y) (r j)) (i : Axis) :
    Gap ((geometry g).normal y i) ((geometry h).normal y i) (normalized h y r i.succ) :=
  quotient_bound (area_lower g hg y) (MovingGraph.jac_pos h hh y)
    (area_bound g h hs) (hs i.succ)

theorem speed_bound (hg : g.n ≠ 0) (hh : h.n ≠ 0) {y : Vec} {r : X}
    (hs : ∀ j, Gap (slope g j y) (slope h j y) (r j)) :
    Gap ((geometry g).speed y) ((geometry h).speed y) (normalized h y r 0) :=
  (quotient_bound (area_lower g hg y) (MovingGraph.jac_pos h hh y)
    (area_bound g h hs) (hs 0)).neg

end Graph

section Signals

/-- Contributions on a sheet that are independent of its geometric frame. -/
structure SignalTol where
  rho : ℝ
  left : Vec
  right : Vec
  upstream : ℝ
  downstream : ℝ
  switch : ℝ
  isentrope : ℝ
  friction : ℝ

structure SignalBounds (p q : Face.Pair) (d : SignalTol) : Prop where
  rho : Gap p.minus.density q.minus.density d.rho
  left : ∀ j, Gap (p.minus.velocity j) (q.minus.velocity j) (d.left j)
  right : ∀ j, Gap (p.plus.velocity j) (q.plus.velocity j) (d.right j)
  upstream : Gap p.minus.thermal q.minus.thermal d.upstream
  downstream : Gap p.plus.thermal q.plus.thermal d.downstream
  switch : Gap (wavePart p 1) (wavePart q 1) d.switch
  isentrope : Gap (cold p) (cold q) d.isentrope
  coefficient : Gap (friction p) (friction q) d.friction

def framed (q : Face.Pair) (d : SignalTol) (n : Vec) (v : ℝ) : TraceTol where
  rho := d.rho
  left := d.left
  right := d.right
  normal := n
  speed := v
  upstream := d.upstream + d.switch * |q.minus.thermal|
  downstream := d.downstream + d.switch * |q.plus.thermal|
  isentrope := d.isentrope
  friction := d.friction

theorem signal_frame {p q : Face.Pair} {d : SignalTol} {n : Vec} {v : ℝ}
    (h : SignalBounds p q d) (hn : ∀ j, Gap (p.normal j) (q.normal j) (n j))
    (hv : Gap p.speed q.speed v) : TraceBounds p q (framed q d n v) :=
  ⟨h.rho, h.left, h.right, hn, hv,
    (mode_bound p q h.upstream).loosen
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.switch (abs_nonneg _))),
    (mode_bound p q h.downstream).loosen
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.switch (abs_nonneg _))),
    h.isentrope, h.coefficient⟩

/-- Add the price of evaluating a reconstructed field at a displaced
point to any bounds at matching coordinates. -/
def plusCell {I : Type*} (a b : CellTol I) : CellTol I :=
  ⟨a.rho+b.rho, a.energy+b.energy, a.velocity+b.velocity, a.transfer+b.transfer,
    a.tau+b.tau, a.grad+b.grad, a.flag+b.flag, a.pressure+b.pressure, a.flux+b.flux⟩

namespace CellBounds

theorem combine {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace D]
    [MeasurableSpace F] {p : Flow C E I} {q : Flow C D I} {u : Flow C F I}
    {c : C} {x y z : X} {a b : CellTol I}
    (h : CellBounds p q c x y a) (k : CellBounds q u c y z b) :
    CellBounds p u c x z (plusCell a b) where
  rho i := (h.rho i).chain (k.rho i)
  energy i := (h.energy i).chain (k.energy i)
  velocity i j := (h.velocity i j).chain (k.velocity i j)
  transfer i l j := (h.transfer i l j).chain (k.transfer i l j)
  tau i l j := (h.tau i l j).chain (k.tau i l j)
  grad i l j := (h.grad i l j).chain (k.grad i l j)
  flag i b := (h.flag i b).chain (k.flag i b)
  pressure i := (h.pressure i).chain (k.pressure i)
  flux i j := (h.flux i j).chain (k.flux i j)

end CellBounds

end Signals

namespace Graph
open Impact.Atlas (Graph face offset project level)
open General.MovingGraph (geometry slope jac)

def direction (g : Impact.Atlas.Graph) (y : Vec) (k : Slot) :=
  fderiv ℝ g.height y (project g.n (basis k))

theorem slope_value (g : Impact.Atlas.Graph) (y : Vec) (k : Slot) :
    MovingGraph.slope g k y = basis k g.n - direction g y k := by
  have e (t : ℝ) :
      project g.n (ray k (face g y) t) = y + t • project g.n (basis k) := by
    funext j
    simp [project, ray, face, Impact.Atlas.ins_other]
  have r : HasDerivAt (fun t : ℝ => y + t • project g.n (basis k))
      (project g.n (basis k)) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (project g.n (basis k))).const_add y)
  have sd : HasFDerivAt g.height (fderiv ℝ g.height y) (y + (0:ℝ) • project g.n (basis k)) := by
    simpa using (g.smooth.differentiable le_rfl y).hasFDerivAt
  have ht := sd.comp_hasDerivAt 0 r
  have target := along ((Impact.Atlas.level_smooth g).differentiable le_rfl (face g y)) k
  have tv : HasDerivAt (fun t => level g (ray k (face g y) t))
      (basis k g.n - direction g y k) 0 := by
    simp only [level, e]
    exact ((show HasDerivAt (fun t : ℝ => ray k (face g y) t g.n) (basis k g.n) 0 by
      simpa [ray] using (((hasDerivAt_id' (0 : ℝ)).mul_const (basis k g.n)).const_add
        (face g y g.n))).sub ht)
  exact target.unique tv

theorem slope_error {g h : Impact.Atlas.Graph} (hn : g.n = h.n) {y : Vec} {k : Slot} {r : ℝ}
    (he : Gap (direction g y k) (direction h y k) r) :
    Gap (MovingGraph.slope g k y) (MovingGraph.slope h k y) r := by
  rw [slope_value, slope_value, hn]
  simpa only [zero_add] using (exact_value (basis k h.n)).sub he

end Graph

namespace Graph
open Impact.Atlas (face offset)
open General.MovingGraph (geometry)

structure Errors (I : Type*) where
  height : Vec → ℝ
  derivative : Vec → X
  cell : Bool → ℝ × Vec → CellTol I
  cellTest : BodyIndex → Bool → ℝ × Vec → ℝ
  signal : Vec → I → SignalTol
  faceTest : Vec → ℝ

variable {I : Type*} {g h : Impact.Atlas.Graph}
  {p q : Flow Bool Vec I} {φ ψ : Scalar} {u : Errors I}

/-- Geometry conditions for a pair of graphs over the same axis. -/
structure Shape (g h : Impact.Atlas.Graph) (u : Errors I) : Prop where
  spatial : h.n ≠ 0
  common : g.n = h.n
  height : ∀ y, Gap (g.height y) (h.height y) (u.height y)
  derivative : ∀ y j, Gap (direction g y j) (direction h y j) (u.derivative y j)

def sampleFace (p : Flow Bool Vec I) (y : Vec) (x : X) (i : I) : Face.Pair :=
  { p.face y i with
    minus := traceAt (p.field false i) x (p.entropy false i x)
    plus := traceAt (p.field true i) x (p.entropy true i x) }

theorem sample_eq (hp : p.geo = geometry g) (y : Vec) (i : I) :
    sampleFace p y (face g y) i = p.face y i := by
  simp only [sampleFace, Flow.face, hp, geometry]

/-- Pointwise and trace tests run over balls around computed sites.
Only the numerical graph h is used to locate these balls. -/
structure Tubes (h : Impact.Atlas.Graph) (p q : Flow Bool Vec I) (φ ψ : Scalar)
    (u : Errors I) : Prop where
  cell : ∀ c, ∀ᵐ z ∂samples.cell c, ∀ x, dist x (offset h z.2 z.1) ≤ u.height z.2 →
    CellBounds p q c x (offset h z.2 z.1) (u.cell c z)
  cellTest : ∀ k c, ∀ᵐ z ∂samples.cell c, ∀ x, dist x (offset h z.2 z.1) ≤ u.height z.2 →
    Gap (bodyWeight φ k x) (bodyWeight ψ k (offset h z.2 z.1)) (u.cellTest k c z)
  trace : ∀ᵐ y ∂samples.face, ∀ x, dist x (face h y) ≤ u.height y →
    ∀ i, SignalBounds (sampleFace p y x i) (q.face y i) (u.signal y i)
  faceTest : ∀ᵐ y ∂samples.face, ∀ x, dist x (face h y) ≤ u.height y →
    Gap (φ x) (ψ (face h y)) (u.faceTest y)

def charges (h : Impact.Atlas.Graph) (q : Flow Bool Vec I) (u : Errors I) :
    Tol Bool I (ℝ × Vec) Vec where
  cell := u.cell
  cellJac _ _ := 0
  cellTest := u.cellTest
  face y i := framed (q.face y i) (u.signal y i)
    (fun j => normalized h y (u.derivative y) j.succ)
    (normalized h y (u.derivative y) 0)
  faceJac y := areaError (u.derivative y)
  faceTest := u.faceTest

theorem inputs (hp : p.geo = geometry g) (hq : q.geo = geometry h) (s : Shape g h u)
    (t : Tubes h p q φ ψ u) :
    Inputs samples (coords g) (coords h) p q φ ψ (charges h q u) := by
  have hg : g.n ≠ 0 := s.common.trans_ne s.spatial
  have hd (y : Vec) (j : Slot) :=
    slope_error s.common (s.derivative y j)
  have at_offset (z : ℝ × Vec) :
      dist (offset g z.2 z.1) (offset h z.2 z.1) ≤ u.height z.2 := by
    rw [offset_distance g h s.common]; exact s.height z.2
  have at_face (y : Vec) : dist (face g y) (face h y) ≤ u.height y := by
    rw [face_distance g h s.common]; exact s.height y
  refine ⟨represents g hp, represents h hq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    filter_upwards [t.cell c] with z hz using hz _ (at_offset z)
  · exact fun _ => Filter.Eventually.of_forall fun _ => exact_value 1
  · intro k c
    filter_upwards [t.cellTest k c] with z hz using hz _ (at_offset z)
  · filter_upwards [t.trace] with y hy
    intro i
    have ht := hy _ (at_face y) i
    rw [sample_eq hp] at ht
    refine signal_frame ht ?_ ?_
    · intro j
      simp only [Flow.face, hp, hq]
      exact normal_bound g h hg s.spatial (hd y) j
    · simp only [Flow.face, hp, hq]
      exact speed_bound g h hg s.spatial (hd y)
  · exact Filter.Eventually.of_forall fun y => area_bound g h (hd y)
  · filter_upwards [t.faceTest] with y hy
    rw [hp, hq]
    exact hy _ (at_face y)

variable [Fintype I]

theorem moving_certificate (hp : p.geo = geometry g) (hq : q.geo = geometry h)
    (s : Shape g h u) (t : Tubes h p q φ ψ u)
    (hs : Solution p) (ht : Test p.geo.zone φ) (hf : FiniteHeat p φ)
    (hn : Readable q ψ) (hi : Payable samples (coords h) q ψ (charges h q u))
    {d a e : Readouts} (hd : ReadingBounds d a e) :
    let b := budget samples (coords h) q ψ (charges h q u)
    (∀ i, Gap (p.eight φ d i) (q.eight ψ a i) (b.eight e i)) ∧
    (∑ i, p.eight φ d i) = d.stopped + p.outflow φ - p.reversible φ ∧
    |imbalance q ψ| ≤ b.net + ∑ j, b.six j := by
  obtain ⟨h₁,h₂,_,_,h₃⟩ := certify (inputs hp hq s t) hs ht hf hn hi hd
  exact ⟨h₁,h₂,h₃⟩

end Graph

section Projections

/-- Outer relaxation retaining the common net interval. The target
constraint is on six entries. The three readouts are applied afterwards. -/
structure Strip where
  lower : Fin 6 → ℝ
  upper : Fin 6 → ℝ
  low : ℝ
  high : ℝ

namespace Strip
variable (b : Strip)

structure Accepts (x : Fin 6 → ℝ) : Prop where
  between : ∀ i, b.lower i ≤ x i ∧ x i ≤ b.upper i
  netLow : b.low ≤ ∑ i, x i
  netHigh : (∑ i, x i) ≤ b.high

structure Consistent : Prop where
  ordered : ∀ i, b.lower i ≤ b.upper i
  total : b.low ≤ b.high
  first : (∑ i, b.lower i) ≤ b.high
  last : b.low ≤ ∑ i, b.upper i

/-- The feasibility check is purely arithmetic. -/
theorem feasible_iff : (∃ x, b.Accepts x) ↔ b.Consistent := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨fun i => (h.between i).1.trans (h.between i).2, h.netLow.trans h.netHigh,
      (sum_le_sum fun i _ => (h.between i).1).trans h.netHigh,
      h.netLow.trans (sum_le_sum fun i _ => (h.between i).2)⟩
  · intro h
    obtain ⟨x,e,m⟩ := Recovery.fit_sum b.lower b.upper (max b.low (∑ i, b.lower i)) h.ordered
      (le_max_right _ _) (max_le h.last (sum_le_sum fun i _ => h.ordered i))
    exact ⟨x, m, by rw [e]; exact le_max_left _ _,
      by rw [e]; exact max_le h.total h.first⟩

def lo (i : Fin 6) := max (b.lower i) (b.low - ∑ j ∈ univ.erase i, b.upper j)
def hi (i : Fin 6) := min (b.upper i) (b.high - ∑ j ∈ univ.erase i, b.lower j)

theorem projection {x : Fin 6 → ℝ} (h : b.Accepts x) (i : Fin 6) :
    b.lo i ≤ x i ∧ x i ≤ b.hi i := by
  have e := add_sum_erase (univ : Finset (Fin 6)) x (mem_univ i)
  refine ⟨max_le (h.between i).1 ?_, le_min (h.between i).2 ?_⟩
  · rw [sub_le_iff_le_add]
    exact (h.netLow.trans e.ge).trans (add_le_add le_rfl (sum_le_sum fun j _ => (h.between j).2))
  · rw [le_sub_iff_add_le]
    exact (add_le_add le_rfl (sum_le_sum fun j _ => (h.between j).1)).trans (e.le.trans h.netHigh)

theorem update_sum (f : Fin 6 → ℝ) (i : Fin 6) (z : ℝ) :
    ∑ j, Function.update f i z j = z + ∑ j ∈ univ.erase i, f j := by
  rw [← add_sum_erase univ _ (mem_univ i), Function.update_self]
  exact congrArg (z + ·) (sum_congr rfl fun j hj =>
    Function.update_of_ne (mem_erase.mp hj).1 _ _)

/-- The bounds are exact for the independent six intervals intersected
with the net strip. No assertion of PDE attainability is made here. -/
theorem projection_iff (h : b.Consistent) (i : Fin 6) (z : ℝ) :
    (∃ x, b.Accepts x ∧ x i = z) ↔ b.lo i ≤ z ∧ z ≤ b.hi i := by
  constructor
  · rintro ⟨x,f,rfl⟩
    exact b.projection f i
  · rintro ⟨hl,hu⟩
    obtain ⟨l,l'⟩ := max_le_iff.mp hl
    obtain ⟨u,u'⟩ := le_min_iff.mp hu
    let c : Strip := ⟨Function.update b.lower i z, Function.update b.upper i z, b.low,b.high⟩
    have feasible : c.Consistent := by
      constructor
      · intro j
        by_cases hj : j = i
        · subst j
          simp [c]
        · simpa only [c, Function.update_of_ne hj] using h.ordered j
      · exact h.total
      · dsimp only [c]
        rw [update_sum]
        exact le_sub_iff_add_le.mp u'
      · dsimp only [c]
        rw [update_sum]
        exact sub_le_iff_le_add.mp l'
    obtain ⟨x,v⟩ := c.feasible_iff.mpr feasible
    have he : x i = z := by
      have w := v.between i
      simp only [c, Function.update_self] at w
      exact le_antisymm w.2 w.1
    refine ⟨x, ⟨?_, v.netLow, v.netHigh⟩, he⟩
    intro j
    by_cases hj : j = i
    · simpa only [hj, he] using And.intro l u
    · simpa only [c, Function.update_of_ne hj] using v.between j

theorem corners (h : b.Consistent) (i : Fin 6) :
    ∃ x y, b.Accepts x ∧ b.Accepts y ∧ x i = b.lo i ∧ y i = b.hi i := by
  obtain ⟨z,hz⟩ := b.feasible_iff.mpr h
  obtain ⟨l,u⟩ := b.projection hz i
  obtain ⟨x,v,e⟩ := (b.projection_iff h i _).mpr ⟨le_rfl,l.trans u⟩
  obtain ⟨y,w,f⟩ := (b.projection_iff h i _).mpr ⟨l.trans u,le_rfl⟩
  exact ⟨x,y,v,w,e,f⟩

end Strip

variable {C D E I : Type*} [MeasurableSpace E] [MeasurableSpace D] [Fintype C] [Fintype I]

def strip (q : Flow C D I) (ψ : Scalar) (r : Budget) : Strip where
  lower i := if i.val < 5 then max 0 (components q ψ i - r.six i) else components q ψ i - r.six i
  upper i := components q ψ i + r.six i
  low := net q ψ - r.net
  high := net q ψ + r.net

theorem in_strip {p : Flow C E I} {q : Flow C D I} {φ ψ : Scalar} {r : Budget}
    (h : Channels p q φ ψ r) (hs : Solution p) (ht : Test p.geo.zone φ)
    (hf : FiniteHeat p φ) (hn : ∀ x, 0 ≤ φ x) :
    (strip q ψ r).Accepts (components p φ) := by
  have b := abs_le.mp h.boundary
  rw [← component_balance hs ht hf] at b
  refine ⟨?_, by simp only [strip]; linarith only [b],
    by simp only [strip]; linarith only [b]⟩
  intro i
  have c := abs_le.mp (h.component i)
  simp only [strip]
  refine ⟨?_, by linarith only [c]⟩
  split
  · exact max_le (component_sign hs hn i (by assumption)) (by linarith only [c])
  · linarith only [c]

end Projections

namespace Strip

/-- Readout signs at the two corners alternate. Taking the upper corner of
all three readings at once generally gives the wrong width. -/
def down (a e : Readouts) : Readouts :=
  ⟨a.space-e.space, a.time+e.time, a.stopped-e.stopped⟩

def up (a e : Readouts) : Readouts :=
  ⟨a.space+e.space, a.time-e.time, a.stopped+e.stopped⟩

variable (b : Strip) (a e : Readouts)

def left : Fin 8 → ℝ :=
  ![b.lo 0, b.lo 1, b.lo 2, b.lo 3, b.lo 4,
    (down a e).space + b.lo 5, (up a e).time - (up a e).space,
    (down a e).stopped - (down a e).time]

def right : Fin 8 → ℝ :=
  ![b.hi 0, b.hi 1, b.hi 2, b.hi 3, b.hi 4,
    (up a e).space + b.hi 5, (down a e).time - (down a e).space,
    (up a e).stopped - (up a e).time]

def Permits (y : Fin 8 → ℝ) : Prop :=
  ∃ x d, b.Accepts x ∧ ReadingBounds d a e ∧ assemble x d = y

theorem enclose {y : Fin 8 → ℝ} (h : b.Permits a e y) (i : Fin 8) :
    b.left a e i ≤ y i ∧ y i ≤ b.right a e i := by
  obtain ⟨x,d,hx,hd,rfl⟩ := h
  have ds := abs_le.mp hd.space
  have dt := abs_le.mp hd.time
  have dr := abs_le.mp hd.stopped
  fin_cases i
  · exact b.projection hx 0
  · exact b.projection hx 1
  · exact b.projection hx 2
  · exact b.projection hx 3
  · exact b.projection hx 4
  · exact ⟨add_le_add (show a.space-e.space ≤ d.space by linarith only [ds])
        (b.projection hx 5).1,
      add_le_add (show d.space ≤ a.space+e.space by linarith only [ds])
        (b.projection hx 5).2⟩
  · change a.time - e.time - (a.space + e.space) ≤ d.time - d.space ∧
      d.time - d.space ≤ a.time + e.time - (a.space - e.space)
    constructor <;> linarith only [ds,dt]
  · change a.stopped - e.stopped - (a.time + e.time) ≤ d.stopped - d.time ∧
      d.stopped - d.time ≤ a.stopped + e.stopped - (a.time - e.time)
    constructor <;> linarith only [dt,dr]

theorem reading_corners {d : Readouts} (h : ReadingBounds d a e) :
    ReadingBounds (down a e) a e ∧ ReadingBounds (up a e) a e := by
  have hs := h.space.nonnegative
  have ht := h.time.nonnegative
  have hr := h.stopped.nonnegative
  constructor <;> constructor <;> simp only [Gap, down, up, abs_le] <;>
    constructor <;> linarith only [hs,ht,hr]

def index : Fin 8 → Fin 6 := ![0,1,2,3,4,5,5,5]

theorem ends {y : Fin 8 → ℝ} (h : b.Permits a e y) (i : Fin 8) :
    ∃ l u, b.Permits a e l ∧ b.Permits a e u ∧ l i = b.left a e i ∧ u i = b.right a e i := by
  obtain ⟨z,d,hz,hd,_⟩ := h
  obtain ⟨x,w,hx,hw,f,g⟩ := b.corners (b.feasible_iff.mp ⟨z,hz⟩) (index i)
  obtain ⟨hl,hu⟩ := reading_corners a e hd
  let d₁ := if i = 6 then up a e else down a e
  let d₂ := if i = 6 then down a e else up a e
  have h₁ : ReadingBounds d₁ a e := by unfold d₁; split <;> assumption
  have h₂ : ReadingBounds d₂ a e := by unfold d₂; split <;> assumption
  refine ⟨assemble x d₁, assemble w d₂, ⟨x,d₁,hx,h₁,rfl⟩, ⟨w,d₂,hw,h₂,rfl⟩, ?_⟩
  fin_cases i <;> simp [index] at f g <;> simp [assemble, left, right, d₁, d₂, f, g]

/-- Simultaneous componentwise error guarantee, sharp in the relaxation.
The estimate itself need not be an admissible ledger. -/
theorem minimax {y : Fin 8 → ℝ} (h : b.Permits a e y) (R : Fin 8 → ℝ) :
    (∃ z : Fin 8 → ℝ, ∀ v, b.Permits a e v → ∀ i, Gap (v i) (z i) (R i)) ↔
      ∀ i, b.right a e i - b.left a e i ≤ 2 * R i := by
  constructor
  · rintro ⟨z,hz⟩ i
    obtain ⟨l,u,hl,hu,el,eu⟩ := b.ends a e h i
    have f := abs_le.mp (hz l hl i)
    have g := abs_le.mp (hz u hu i)
    linarith only [f,g,el,eu]
  · intro he
    refine ⟨fun i => (b.left a e i + b.right a e i)/2, ?_⟩
    intro v hv i
    have f := b.enclose a e hv i
    exact abs_le.mpr ⟨by linarith only [f,he i], by linarith only [f,he i]⟩

end Strip

section Application
variable {C E D I : Type*} [MeasurableSpace E] [MeasurableSpace D] [Fintype C] [Fintype I]
  {p : Flow C E I} {q : Flow C D I} {φ ψ : Scalar} {r : Budget} {d a e : Readouts}

theorem permits (h : Channels p q φ ψ r) (hs : Solution p) (ht : Test p.geo.zone φ)
    (hf : FiniteHeat p φ) (hn : ∀ x, 0 ≤ φ x) (hd : ReadingBounds d a e) :
    (strip q ψ r).Permits a e (p.eight φ d) :=
  ⟨components p φ,d,in_strip h hs ht hf hn,hd,(assemble_flow p φ d).symm⟩

theorem optimized {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Samples C A B} {P : Coordinates C E A B} {Q : Coordinates C D A B} {δ : Tol C I A B}
    (h : Inputs μ P Q p q φ ψ δ) (hp : Solution p) (ht : Test p.geo.zone φ)
    (hf : FiniteHeat p φ) (hn : ∀ x, 0 ≤ φ x) (hq : Readable q ψ) (hi : Payable μ Q q ψ δ)
    (u : ReadingBounds d a e) :
    let b := strip q ψ (budget μ Q q ψ δ)
    (∀ i, b.left a e i ≤ p.eight φ d i ∧ p.eight φ d i ≤ b.right a e i) ∧
    (∀ R : Fin 8 → ℝ, (∃ z : Fin 8 → ℝ, ∀ v, b.Permits a e v → ∀ i, Gap (v i) (z i) (R i)) ↔
      ∀ i, b.right a e i - b.left a e i ≤ 2 * R i) := by
  have allowed := permits (integrated h (readable_of_regular hp.regular ht hf) hq hi) hp ht hf hn u
  exact ⟨Strip.enclose _ _ _ allowed, Strip.minimax _ _ _ allowed⟩

end Application

end Kasumi.Validation.Heat
#print axioms Kasumi.Validation.Heat.exact_value
#print axioms Kasumi.Validation.Heat.Gap.nonnegative
#print axioms Kasumi.Validation.Heat.Gap.symm
#print axioms Kasumi.Validation.Heat.Gap.loosen
#print axioms Kasumi.Validation.Heat.Gap.chain
#print axioms Kasumi.Validation.Heat.Gap.add
#print axioms Kasumi.Validation.Heat.Gap.neg
#print axioms Kasumi.Validation.Heat.Gap.sub
#print axioms Kasumi.Validation.Heat.Gap.half
#print axioms Kasumi.Validation.Heat.Gap.mul
#print axioms Kasumi.Validation.Heat.sum_gap
#print axioms Kasumi.Validation.Heat.shifted
#print axioms Kasumi.Validation.Heat.integral_gap
#print axioms Kasumi.Validation.Heat.identity_law
#print axioms Kasumi.Validation.Heat.mask_law
#print axioms Kasumi.Validation.Heat.pull_integral
#print axioms Kasumi.Validation.Heat.chart_gap
#print axioms Kasumi.Validation.Heat.exact_gate
#print axioms Kasumi.Validation.Heat.unknown_gate
#print axioms Kasumi.Validation.Heat.local_shear
#print axioms Kasumi.Validation.Heat.local_current
#print axioms Kasumi.Validation.Heat.local_compression
#print axioms Kasumi.Validation.Heat.visc_mask
#print axioms Kasumi.Validation.Heat.local_visc
#print axioms Kasumi.Validation.Heat.local_drag
#print axioms Kasumi.Validation.Heat.local_body
#print axioms Kasumi.Validation.Heat.body_finite
#print axioms Kasumi.Validation.Heat.shock_product
#print axioms Kasumi.Validation.Heat.press_product
#print axioms Kasumi.Validation.Heat.slip_product
#print axioms Kasumi.Validation.Heat.caloric_bound
#print axioms Kasumi.Validation.Heat.mode_bound
#print axioms Kasumi.Validation.Heat.mass_bound
#print axioms Kasumi.Validation.Heat.local_shock
#print axioms Kasumi.Validation.Heat.local_press
#print axioms Kasumi.Validation.Heat.local_slip
#print axioms Kasumi.Validation.Heat.local_sheet
#print axioms Kasumi.Validation.Heat.sheet_finite
#print axioms Kasumi.Validation.Heat.mask_represents
#print axioms Kasumi.Validation.Heat.readable_of_regular
#print axioms Kasumi.Validation.Heat.integrated
#print axioms Kasumi.Validation.Heat.reading_exact
#print axioms Kasumi.Validation.Heat.assemble_total
#print axioms Kasumi.Validation.Heat.assemble_flow
#print axioms Kasumi.Validation.Heat.component_balance
#print axioms Kasumi.Validation.Heat.component_sign
#print axioms Kasumi.Validation.Heat.Channels.component
#print axioms Kasumi.Validation.Heat.Channels.boundary
#print axioms Kasumi.Validation.Heat.Channels.eight
#print axioms Kasumi.Validation.Heat.Channels.total
#print axioms Kasumi.Validation.Heat.imbalance_eq
#print axioms Kasumi.Validation.Heat.consistency
#print axioms Kasumi.Validation.Heat.certify
#print axioms Kasumi.Validation.Heat.Graph.shear_preserving
#print axioms Kasumi.Validation.Heat.Graph.offset_preserving
#print axioms Kasumi.Validation.Heat.Graph.half_preserving
#print axioms Kasumi.Validation.Heat.Graph.represents
#print axioms Kasumi.Validation.Heat.Graph.offset_distance
#print axioms Kasumi.Validation.Heat.Graph.face_distance
#print axioms Kasumi.Validation.Heat.Graph.area_lower
#print axioms Kasumi.Validation.Heat.Graph.area_bound
#print axioms Kasumi.Validation.Heat.Graph.quotient_bound
#print axioms Kasumi.Validation.Heat.Graph.normal_bound
#print axioms Kasumi.Validation.Heat.Graph.speed_bound
#print axioms Kasumi.Validation.Heat.signal_frame
#print axioms Kasumi.Validation.Heat.CellBounds.combine
#print axioms Kasumi.Validation.Heat.Graph.slope_value
#print axioms Kasumi.Validation.Heat.Graph.slope_error
#print axioms Kasumi.Validation.Heat.Graph.sample_eq
#print axioms Kasumi.Validation.Heat.Graph.inputs
#print axioms Kasumi.Validation.Heat.Graph.moving_certificate
#print axioms Kasumi.Validation.Heat.Strip.feasible_iff
#print axioms Kasumi.Validation.Heat.Strip.projection
#print axioms Kasumi.Validation.Heat.Strip.update_sum
#print axioms Kasumi.Validation.Heat.Strip.projection_iff
#print axioms Kasumi.Validation.Heat.Strip.corners
#print axioms Kasumi.Validation.Heat.in_strip
#print axioms Kasumi.Validation.Heat.Strip.enclose
#print axioms Kasumi.Validation.Heat.Strip.reading_corners
#print axioms Kasumi.Validation.Heat.Strip.ends
#print axioms Kasumi.Validation.Heat.Strip.minimax
#print axioms Kasumi.Validation.Heat.permits
#print axioms Kasumi.Validation.Heat.optimized
