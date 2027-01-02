import GeneralConservative

/-! Pressure and the isotropic part of viscous stress in the open system.
All face and volume currents use their combination. Only the split into
pressure work and viscous heating distinguishes these changes in the energy
account. A prescribed dissipative law or pressure law can restrict the shift. -/
noncomputable section
namespace Kasumi.General.StressShift
open Coupled MeasureTheory Finset

def alter (b : Bulk.Field) (a : Scalar) : Bulk.Field :=
  { b with pressure := fun x => b.pressure x + a x
           τ := fun x i j => b.τ x i j + if i = j then a x else 0 }

variable (b : Bulk.Field) (a : Scalar) (x : X)

theorem stress : (alter b a).stress = b.stress := by
  funext y i j
  simp only [Bulk.Field.stress, alter]
  split <;> ring

theorem momentum : (alter b a).momentum = b.momentum := by
  funext i k y
  simp only [Bulk.Field.momentum, Bulk.Field.traction, stress]
  rfl

theorem total : (alter b a).total = b.total := by
  funext k y
  simp only [Bulk.Field.total, momentum]
  rfl

theorem currents :
    (alter b a).mass = b.mass ∧ (alter b a).momentum = b.momentum ∧
    (alter b a).total = b.total ∧ (alter b a).thermal = b.thermal ∧
    (alter b a).column = b.column ∧ (alter b a).evolution = b.evolution :=
  ⟨rfl, momentum b a, total b a, rfl, rfl, rfl⟩

theorem traces (s : ℝ) : traceAt (alter b a) x s = traceAt b x s := by
  simp only [traceAt, stress]
  rfl

theorem viscous :
    (alter b a).viscous x = b.viscous x + a x * trace (b.grad x) := by
  change contract (alter b a |>.τ x) (b.grad x) = _
  simp only [Bulk.Field.viscous, alter, contract, trace, add_mul, sum_add_distrib,
    ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, mul_sum]

theorem compression :
    (alter b a).compression x = b.compression x - a x * trace (b.grad x) := by
  change -(b.pressure x + a x) * trace (b.grad x) = _
  rw [Bulk.Field.compression]
  ring

theorem recovery :
    trace ((alter b a).τ x) = trace (b.τ x) + 3 * a x := by
  simp [trace, alter, sum_add_distrib]

theorem removes_shift :
    trace ((alter b a).τ x) = trace (b.τ x) ↔ a x = 0 := by
  rw [recovery]
  constructor <;> intro h <;> linarith only [h]

theorem prescribed (h : a x = 0) :
    (alter b a).pressure x = b.pressure x ∧ (alter b a).τ x = b.τ x := by
  simp [alter, h]

theorem regular (h : b.Regular x) : (alter b a).Regular x := by
  refine ⟨h.potential, h.velocity, h.deform, h.m, ?_, h.u⟩
  rw [momentum]
  exact h.p

variable {C E I : Type*} [MeasurableSpace E] (p : Flow C E I) (s : C → I → Scalar)

def shift : Flow C E I :=
  { p with field := fun c i => alter (p.field c i) (s c i) }

theorem faces (f : E) (i : I) : (shift p s).face f i = p.face f i := by
  simp only [Flow.face, shift, traces]

theorem compatible (h : Compatible p) : Compatible (shift p s) :=
  ⟨h.columns, h.matrix⟩

theorem smooth (h : RegularCurrents p) : RegularCurrents (shift p s) := by
  refine ⟨h.mass, ?_, ?_, h.thermal, h.piola, h.evolution⟩
  · intro i j c k
    simp only [Flow.current, shift, momentum]
    exact h.momentum i j c k
  · intro i c k
    simp only [Flow.current, shift, total]
    exact h.energy i c k

variable [Fintype I]

def increment (c : C) (y : X) (i : I) := s c i y * trace ((p.field c i).grad y)

theorem laws (c : C) (i : I) (h : (p.atPoint c x i).Laws) :
    ((shift p s).atPoint c x i).Laws := by
  refine ⟨regular _ _ _ h.regular, h.density, h.mass, ?_, ?_, h.piola, h.evolution⟩
  · simp only [Flow.atPoint, shift, momentum]
    exact h.momentum
  · simp only [Flow.atPoint, shift, total]
    exact h.energy

theorem interior (c : C) (h : Interior p c x)
    (hn : ∀ i, 0 ≤ (p.atPoint c x i).viscous + increment p s c x i) :
    Interior (shift p s) c x := by
  refine ⟨fun i => laws x p s c i (h.laws i), ?_, h.reaction, h.dissipate, h.energy⟩
  intro i
  change 0 ≤ (alter (p.field c i) (s c i)).viscous x
  rw [viscous]
  exact hn i

theorem solution [Fintype C] (h : Solution p)
    (hn : ∀ c, ∀ᵐ y ∂volume.restrict (p.geo.cell c), ∀ i,
      0 ≤ (p.atPoint c y i).viscous + increment p s c y i) :
    Solution (shift p s) := by
  refine ⟨h.geometry, h.cover, smooth p s h.regular, ?_, ?_⟩
  · intro c
    filter_upwards [h.interior c, hn c] with y hy hm
    exact interior y p s c hy hm
  · filter_upwards [h.transmission] with f hf
    intro i
    rw [faces]
    exact hf i

def gain (k : Bool) (c : C) (y : X) :=
  ∑ i, if p.solid c i = k then increment p s c y i else 0

theorem compression_change :
    (shift p s).compression = fun c y =>
      p.compression c y - (gain p s false c y + gain p s true c y) := by
  funext c y
  simp only [Flow.compression, Flow.atPoint, Bulk.Point.compression, shift,
    compression, gain, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [increment]
  cases p.solid c i <;> simp

theorem visc_change (k : Bool) :
    (shift p s).visc k = fun c y => p.visc k c y + gain p s k c y := by
  funext c y
  simp only [Flow.visc, loss, Flow.solid, Flow.atPoint, Bulk.Point.viscous, shift,
    viscous, gain, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [increment]
  split <;> simp

theorem unchanged_channels :
    (shift p s).shock = p.shock ∧ (shift p s).slip = p.slip ∧
    (shift p s).press = p.press ∧ (shift p s).drag = p.drag := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · funext f
    simp only [Flow.shock, faces]
  · funext f
    simp only [Flow.slip, faces]
  · funext f
    simp only [Flow.press, faces]

def scale (d : C → I → Scalar) (t : ℝ) : C → I → Scalar := fun c i y => t * d c i y

theorem scale_gain (t : ℝ) (k : Bool) :
    gain p (scale s t) k = fun c y => t * gain p s k c y := by
  funext c y
  simp only [gain, increment, scale, mul_sum, mul_assoc, mul_ite, mul_zero]

variable {φ : Scalar}

theorem finite (h : FiniteHeat p φ) (bnd : ∀ k, p.geo.bulkOK φ (gain p s k)) :
    FiniteHeat (shift p s) φ := by
  obtain ⟨hs, hl, hw, hd⟩ := unchanged_channels p s
  constructor
  · rw [compression_change]
    intro c
    simp only [sub_mul, add_mul]
    exact (h.compression c).sub ((bnd false c).add (bnd true c))
  · rw [hd]
    exact h.drag
  · intro k
    rw [visc_change]
    intro c
    simp only [add_mul]
    exact (h.visc k c).add (bnd k c)
  · rw [hw]
    exact h.press
  · rw [hs]
    exact h.shock
  · rw [hl]
    exact h.slip

theorem scales (h : ∀ k, p.geo.bulkOK φ (gain p s k)) (t : ℝ) :
    ∀ k, p.geo.bulkOK φ (gain p (scale s t) k) := by
  intro k c
  simp only [scale_gain, mul_assoc]
  exact (h k c).const_mul t

variable [Fintype C]

theorem integrated (h : FiniteHeat p φ) (bnd : ∀ k, p.geo.bulkOK φ (gain p s k))
    (k : Bool) (t : ℝ) :
    p.geo.body φ ((shift p (scale s t)).visc k) =
      p.geo.body φ (p.visc k) + t * p.geo.body φ (gain p s k) := by
  rw [visc_change, scale_gain]
  simp only [Geometry.body, mul_sum, ← sum_add_distrib, add_mul, mul_assoc]
  apply sum_congr rfl
  intro c _
  rw [integral_add (h.visc k c) ((bnd k c).const_mul t), integral_const_mul]

theorem scaled_solution (h : Solution p)
    (hn : ∀ c, ∀ᵐ y ∂volume.restrict (p.geo.cell c), ∀ i, 0 ≤ increment p s c y i)
    (t : ℝ) (ht : 0 ≤ t) : Solution (shift p (scale s t)) := by
  apply solution p _ h
  intro c
  filter_upwards [h.interior c, hn c] with y hy hm
  intro i
  exact add_nonneg (hy.viscosity i) (by
    simpa only [increment, scale, mul_assoc] using mul_nonneg ht (hm i))

/-- Arbitrary data sets may include the initial slice, boundaries and interior sensors.
No derivatives of pressure or viscous stress are individually prescribed here. -/
structure SameData (q : Flow C E I) (D : C → I → Set X) : Prop where
  geometry : q.geo = p.geo
  phase : q.phase = p.phase
  transfer : q.transfer = p.transfer
  input : q.input = p.input
  entropy : q.entropy = p.entropy
  mode : q.mode = p.mode
  states : ∀ c i, (q.field c i).ρ = (p.field c i).ρ ∧
    (q.field c i).v = (p.field c i).v ∧ (q.field c i).e = (p.field c i).e ∧
    (q.field c i).q = (p.field c i).q ∧ (q.field c i).F = (p.field c i).F ∧
    (q.field c i).W = (p.field c i).W ∧ (q.field c i).stress = (p.field c i).stress
  prescribed : ∀ c i, ∀ y ∈ D c i, (q.field c i).pressure y = (p.field c i).pressure y ∧
    (q.field c i).τ y = (p.field c i).τ y
  currents : ∀ c i,
    (q.field c i).mass = (p.field c i).mass ∧ (q.field c i).momentum = (p.field c i).momentum ∧
    (q.field c i).total = (p.field c i).total ∧ (q.field c i).thermal = (p.field c i).thermal ∧
    (q.field c i).column = (p.field c i).column ∧ (q.field c i).evolution = (p.field c i).evolution
  faces : ∀ f i, q.face f i = p.face f i

variable {D : C → I → Set X}

omit [Fintype C] [Fintype I] in
theorem same (hz : ∀ c i, ∀ y ∈ D c i, s c i y = 0) (t : ℝ) :
    SameData p (shift p (scale s t)) D := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    fun c i => ⟨rfl, rfl, rfl, rfl, rfl, rfl, stress _ _⟩, ?_,
    fun c i => currents _ _, faces _ _⟩
  intro c i y hy
  exact prescribed (p.field c i) (scale s t c i) y (by simp [scale, hz c i y hy])

/-- An admissible direction with a positive observed gain makes the error
unbounded for every finite prediction from the common data. -/
theorem unbounded (h : Solution p) (hc : Compatible p) (test : Test p.geo.zone φ)
    (hi : FiniteHeat p φ) (hz : ∀ c i, ∀ y ∈ D c i, s c i y = 0)
    (hn : ∀ c, ∀ᵐ y ∂volume.restrict (p.geo.cell c), ∀ i, 0 ≤ increment p s c y i)
    (bnd : ∀ j, p.geo.bulkOK φ (gain p s j))
    (k : Bool) (hp : 0 < p.geo.body φ (gain p s k)) (prediction bound : ℝ) :
    ∃ q : Flow C E I, SameData p q D ∧ Solution q ∧ Compatible q ∧
      FiniteHeat q φ ∧ WeakSystem q φ ∧
      bound < |q.geo.body φ (q.visc k) - prediction| := by
  let b := p.geo.body φ (p.visc k)
  let t := (|bound| + |prediction - b| + 1) / p.geo.body φ (gain p s k)
  have ht : 0 ≤ t := by unfold t; positivity
  have hsol := scaled_solution p s h hn t ht
  have hco := compatible p (scale s t) hc
  have hfin := finite p (scale s t) hi (scales p s bnd t)
  refine ⟨shift p (scale s t), same p s hz t, hsol, hco, hfin,
    weak_system hsol hco test hfin, ?_⟩
  change bound < |p.geo.body φ ((shift p (scale s t)).visc k) - prediction|
  rw [integrated p s hi bnd, show t * p.geo.body φ (gain p s k) =
      |bound| + |prediction - b| + 1 from div_mul_cancel₀ _ hp.ne']
  apply lt_of_lt_of_le _ (le_abs_self _)
  change bound < b + (|bound| + |prediction - b| + 1) - prediction
  linarith only [le_abs_self bound, le_abs_self (prediction - b)]

def direction (c : C) (i : I) (y : X) := s c i y * trace ((p.field c i).grad y)

omit [Fintype C] [Fintype I] in
theorem square (c : C) (i : I) (y : X) :
    increment p (direction p s) c y i = s c i y * trace ((p.field c i).grad y) ^ 2 := by
  simp only [increment, direction, pow_two, mul_assoc]

/-- Take a nonnegative mask times the divergence. The gain in the selected
channel is strictly positive if the test sees nonzero divergence inside
the mask on a set of positive cell volume. -/
theorem masked (h : Solution p) (hc : Compatible p) (test : Test p.geo.zone φ)
    (hi : FiniteHeat p φ) (hz : ∀ c i, ∀ y ∈ D c i, s c i y = 0)
    (hs : ∀ c i y, 0 ≤ s c i y) (hφ : ∀ y, 0 ≤ φ y)
    (bnd : ∀ k, p.geo.bulkOK φ (gain p (direction p s) k))
    (c : C) (i : I)
    (live : 0 < volume.restrict (p.geo.cell c)
      {y | 0 < φ y ∧ 0 < s c i y ∧ trace ((p.field c i).grad y) ≠ 0})
    (prediction bound : ℝ) :
    ∃ q : Flow C E I, SameData p q D ∧ Solution q ∧ Compatible q ∧
      FiniteHeat q φ ∧ WeakSystem q φ ∧
      bound < |q.geo.body φ (q.visc (p.solid c i)) - prediction| := by
  have pos (u : C) (y : X) (j : I) : 0 ≤ increment p (direction p s) u y j := by
    rw [square]
    exact mul_nonneg (hs u j y) (sq_nonneg _)
  have zero (u : C) (j : I) (y : X) (hy : y ∈ D u j) :
      direction p s u j y = 0 := by simp [direction, hz u j y hy]
  refine unbounded p (direction p s) h hc test hi zero
    (fun u => Filter.Eventually.of_forall (pos u)) bnd _ ?_ prediction bound
  let k := p.solid c i
  have term (u : C) (y : X) (j : I) :
      0 ≤ (if p.solid u j = k then increment p (direction p s) u y j else 0) := by
    split
    · exact pos u y j
    · exact le_rfl
  have nn (u : C) (y : X) : 0 ≤ gain p (direction p s) k u y * φ y :=
    mul_nonneg (sum_nonneg fun j _ => term u y j) (hφ y)
  unfold Geometry.body
  refine sum_pos' (fun u _ => integral_nonneg (nn u)) ⟨c, mem_univ c, ?_⟩
  apply (integral_pos_iff_support_of_nonneg (nn c) (bnd k c)).mpr
  apply live.trans_le
  apply measure_mono
  rintro y ⟨hy, hs', hv⟩
  apply ne_of_gt
  apply mul_pos _ hy
  unfold gain
  refine sum_pos' (fun j _ => term c y j) ⟨i, mem_univ i, ?_⟩
  rw [if_pos rfl, square]
  exact mul_pos hs' (sq_pos_of_ne_zero hv)

def elasticTrace : ℝ :=
  b.ρ x * trace (elastic (Bulk.gradient b.W (b.F x)) (b.F x))

theorem trace_identity :
    3 * b.pressure x = trace (b.τ x) + elasticTrace b x - trace (b.stress x) := by
  simp [Bulk.Field.stress, trace, elasticTrace, sum_add_distrib, ← mul_sum]

/-- Pointwise reconstruction from the three independently bounded traces. -/
theorem pressure_error (v e σ dv de dσ : ℝ)
    (hv : |trace (b.τ x) - v| ≤ dv) (he : |elasticTrace b x - e| ≤ de)
    (hσ : |trace (b.stress x) - σ| ≤ dσ) :
    |b.pressure x - (v + e - σ) / 3| ≤ (dv + de + dσ) / 3 := by
  rw [abs_le] at hv he hσ ⊢
  constructor <;> linarith only [hv, he, hσ, trace_identity b x]

/-- Once the elastic stress is fixed, specifying the viscous trace fixes
the entire pressure / viscous-stress split at a given total stress. -/
theorem split_unique (b' : Bulk.Field)
    (hr : b'.ρ x = b.ρ x) (hf : b'.F x = b.F x) (hw : b'.W = b.W)
    (ht : trace (b'.τ x) = trace (b.τ x)) (hσ : b'.stress x = b.stress x) :
    b'.pressure x = b.pressure x ∧ b'.τ x = b.τ x := by
  have e : elasticTrace b' x = elasticTrace b x := by
    simp only [elasticTrace, hr, hf, hw]
  have eq := trace_identity b' x
  rw [e, ht, hσ, ← trace_identity] at eq
  have hp : b'.pressure x = b.pressure x := by linarith only [eq]
  refine ⟨hp, ?_⟩
  funext i j
  have sameStress := congrFun (congrFun hσ i) j
  simp only [Bulk.Field.stress, hr, hf, hw, hp] at sameStress
  exact add_left_cancel (add_right_cancel sameStress)

end Kasumi.General.StressShift
#print axioms Kasumi.General.StressShift.stress
#print axioms Kasumi.General.StressShift.momentum
#print axioms Kasumi.General.StressShift.total
#print axioms Kasumi.General.StressShift.currents
#print axioms Kasumi.General.StressShift.traces
#print axioms Kasumi.General.StressShift.viscous
#print axioms Kasumi.General.StressShift.compression
#print axioms Kasumi.General.StressShift.recovery
#print axioms Kasumi.General.StressShift.removes_shift
#print axioms Kasumi.General.StressShift.prescribed
#print axioms Kasumi.General.StressShift.regular
#print axioms Kasumi.General.StressShift.faces
#print axioms Kasumi.General.StressShift.compatible
#print axioms Kasumi.General.StressShift.smooth
#print axioms Kasumi.General.StressShift.laws
#print axioms Kasumi.General.StressShift.interior
#print axioms Kasumi.General.StressShift.solution
#print axioms Kasumi.General.StressShift.compression_change
#print axioms Kasumi.General.StressShift.visc_change
#print axioms Kasumi.General.StressShift.unchanged_channels
#print axioms Kasumi.General.StressShift.scale_gain
#print axioms Kasumi.General.StressShift.finite
#print axioms Kasumi.General.StressShift.scales
#print axioms Kasumi.General.StressShift.integrated
#print axioms Kasumi.General.StressShift.scaled_solution
#print axioms Kasumi.General.StressShift.same
#print axioms Kasumi.General.StressShift.unbounded
#print axioms Kasumi.General.StressShift.square
#print axioms Kasumi.General.StressShift.masked
#print axioms Kasumi.General.StressShift.trace_identity
#print axioms Kasumi.General.StressShift.pressure_error
#print axioms Kasumi.General.StressShift.split_unique
