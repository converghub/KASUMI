import GeneralActive
import thermal_current
import box_pulse

/-! Exact open-system obstruction, realized on an eleven-component solution.
Two side currents cancel in every aggregate energy measurement. -/
noncomputable section
namespace Kasumi.General.Twins
open Coupled BoxPulse
open Impact.Atlas hiding Test

abbrev Label := (Unit ⊕ Bool) ⊕ Hidden.I
def index (i : Bool) : Label := .inl (.inr i)

def changeBy (s a : ℝ) (_ : Bool) : Label → Current
  | .inl (.inr i) => pulse s (if i then -a else a)
  | _ => 0

variable (s a : ℝ)

theorem regular (c : Bool) (i : Label) (k : Slot) :
    ContDiff ℝ 1 (changeBy s a c i k) := by
  rcases i with ((i|i)|i)
  · exact contDiff_const
  · exact BoxPulse.regular _ _ _
  · exact contDiff_const

theorem divergence_free (c : Bool) (i : Label) (x : X) :
    divergence (changeBy s a c i) x = 0 := by
  rcases i with ((i|i)|i)
  · simp [changeBy, divergence, dx]
  · exact solenoidal _ _ _
  · simp [changeBy, divergence, dx]

theorem cancel (c : Bool) (k : Slot) (x : X) : ∑ i, changeBy s a c i k x = 0 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_unique, changeBy]
  fin_cases k <;> simp [pulse, width]

theorem boundary {x : X} (h : data s x) (c : Bool) (i : Label) (k : Slot) :
    changeBy s a c i k x = 0 := by
  rcases i with ((i|i)|i)
  · rfl
  · exact at_data _ _ _ h _
  · rfl

variable (q : Shock.Strength) (M Y Z : ℝ)

def base := (Active.base q M Y Z).overlay 1 1 M

def other := ThermalCurrent.shift (base q M Y Z) (changeBy (M-q.Q) a)

theorem density (c : Bool) (i : Label) (x : X) :
    ((base q M Y Z).field c i).ρ x = 0 → changeBy (M-q.Q) a c i 0 x = 0 := by
  rcases i with ((i|i)|i)
  · exact fun _ => rfl
  · exact fun h => False.elim (one_ne_zero (α := ℝ) h)
  · exact fun _ => rfl

theorem traces (y : Vec) (c : Bool) (i : Label) (k : Slot) :
    changeBy (M-q.Q) a c i k ((base q M Y Z).geo.point y) = 0 :=
  boundary _ _ (.inr (.inl (level_face (Shock.plane (M-q.Q)) y))) _ _ _

theorem same {x : X} (h : data (M-q.Q) x) (c : Bool) (i : Label) :
    ((other a q M Y Z).field c i).e x = ((base q M Y Z).field c i).e x ∧
    ((other a q M Y Z).field c i).q x = ((base q M Y Z).field c i).q x :=
  ThermalCurrent.same_data (p := base q M Y Z) (boundary _ _ h _ _)

theorem increment (c : Bool) :
    ((other a q M Y Z).field c (index false)).e (probe (M-q.Q)) =
    ((base q M Y Z).field c (index false)).e (probe (M-q.Q)) + a * (3/16) := by
  change _ + pulse (M-q.Q) a 0 (probe (M-q.Q)) / 1 = _
  rw [reading, div_one]

theorem location : probe (M-q.Q) ∈ (base q M Y Z).geo.cell true := by
  change 0 < (1:ℝ) * level (Shock.plane (M-q.Q)) (probe (M-q.Q))
  change 0 < (1:ℝ) * ((M-q.Q + 1/2) - (M-q.Q)*1)
  linarith

theorem preserves {φ : Scalar} (h : Admissible (base q M Y Z) φ) :
    Admissible (other a q M Y Z) φ := by
  have hf := traces a q M Y Z
  have hsh : (other a q M Y Z).shock = (base q M Y Z).shock := by
    funext y
    simp only [other, Flow.shock, ThermalCurrent.face_eq hf]
  have hsl : (other a q M Y Z).slip = (base q M Y Z).slip := by
    funext y
    simp only [other, Flow.slip, ThermalCurrent.face_eq hf]
  have hpr : (other a q M Y Z).press = (base q M Y Z).press := by
    funext y
    simp only [other, Flow.press, ThermalCurrent.face_eq hf]
  refine ⟨ThermalCurrent.solution h.localLaws (density a q M Y Z) (regular _ _)
    (divergence_free _ _) hf, ThermalCurrent.compatible _ h.traces, h.test, ?_⟩
  refine ⟨h.finite.compression, h.finite.drag, h.finite.visc, ?_, ?_, ?_⟩
  · rw [hpr]
    exact h.finite.press
  · rw [hsh]
    exact h.finite.shock
  · rw [hsl]
    exact h.finite.slip

theorem indistinguishable (φ : Scalar) (d : Readouts) :
    let p := base q M Y Z
    let b := other a q M Y Z
    b.sumCurrent Bulk.Field.thermal = p.sumCurrent Bulk.Field.thermal ∧
    b.sumCurrent Bulk.Field.total = p.sumCurrent Bulk.Field.total ∧
    b.eight φ d = p.eight φ d :=
  ThermalCurrent.eight (density a q M Y Z) (traces a q M Y Z) (cancel _ _) φ d

def box (s : ℝ) (x : X) : Prop :=
  x 0 ∈ Set.Icc (0:ℝ) 1 ∧ |Slide.distance s x| ≤ 1 ∧ |x 2| ≤ 1 ∧ |x 3| ≤ 1

/-- Localize the common heating measurement strictly inside the box where
positivity of the two perturbed energies can be checked. -/
theorem local_test :
    let p := Active.base q M Y Z
    ∃ φ, Admissible p φ ∧ (∀ x, 0 ≤ φ x) ∧ tsupport φ ⊆ {x | box (M-q.Q) x} ∧
      0 < p.geo.window φ ∧ Active.Lit p φ := by
  let U := {x : X | x 0 ∈ Set.Ioo (0:ℝ) 1 ∧ |Slide.distance (M-q.Q) x| < 1 ∧
    |x 2| < 1 ∧ |x 3| < 1}
  have o : IsOpen U :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_lt (Slide.distance_c1 (M-q.Q)).continuous.abs continuous_const).inter
        ((isOpen_lt (continuous_apply 2).abs continuous_const).inter
          (isOpen_lt (continuous_apply 3).abs continuous_const)))
  have pt : Shock.event q M (1/2) ∈ U := by
    obtain ⟨t, r, y, z⟩ := Shock.position q M (1/2)
    simp only [U, Set.mem_setOf_eq, Set.mem_Ioo, Slide.distance, t, r, y, z]
    norm_num
  obtain ⟨ψ,h,n,sup,e,w,k⟩ := Shock.localized (Shock.profile q Y Z) (M-q.Q) q
    o (y := Shock.axis (1/2)) pt
  obtain ⟨u,v,z,f⟩ := Active.channels q M Y Z
  have ep : 0 < ψ (face (Shock.plane (M-q.Q)) (Shock.axis (1/2))) := e.symm ▸ one_pos
  refine ⟨ψ,Active.admissible q M Y Z h.test,n,?_,w,?_⟩
  · intro x hx
    obtain ⟨h0,h1,h2,h3⟩ := sup hx
    exact ⟨⟨h0.1.le,h0.2.le⟩,h1.le,h2.le,h3.le⟩
  · unfold Active.Lit
    rw [u,v,z,f]
    refine ⟨k,Slide.detected_drag _ h.test n ep, ?_, Slide.detected_slip _ h.test n ep⟩
    change 0 < (Slide.flow (M-q.Q)).geo.body ψ ((Slide.flow (M-q.Q)).visc false)
    rw [Slide.fluid_heat]
    exact mul_pos zero_lt_two w

/-- One nonnegative, nontrivial test works simultaneously for every amplitude.
Its five physical readings are strictly positive. The observation point lies
strictly inside the plus cell. The two changed fields agree on all data. -/
theorem family :
    ∃ φ : Scalar, (∀ x, 0 ≤ φ x) ∧ tsupport φ ⊆ {x | box (M-q.Q) x} ∧
      Admissible (base q M Y Z) φ ∧
      (∀ d j, physical j → 0 < (base q M Y Z).eight φ d j) ∧ ∀ b : ℝ,
      let o := other b q M Y Z
      Admissible o φ ∧ WeakSystem o φ ∧
      (∀ x, data (M-q.Q) x → ∀ c i,
        (o.field c i).e x = ((base q M Y Z).field c i).e x ∧
        (o.field c i).q x = ((base q M Y Z).field c i).q x) ∧
      (∀ ψ d, o.eight ψ d = (base q M Y Z).eight ψ d) ∧
      (o.field true (index false)).e (probe (M-q.Q)) =
        ((base q M Y Z).field true (index false)).e (probe (M-q.Q)) + b * (3/16) := by
  obtain ⟨φ, h, nonneg, support, window, lit⟩ := local_test q M Y Z
  have hp := admissible_overlay h 1 1 M
  refine ⟨φ, nonneg, support, hp, fun d => Active.all_positive h nonneg window lit d 1 1 M (by norm_num),
    fun b => ?_⟩
  have ho := preserves b q M Y Z hp
  exact ⟨ho, weak_system ho.localLaws ho.traces ho.test ho.finite, fun _ h => same b q M Y Z h,
    fun ψ d => (indistinguishable b q M Y Z ψ d).2.2, increment b q M Y Z true⟩

theorem no_uniform_bound (estimate cap : ℝ) :
    ∃ a : ℝ, |((other a q M Y Z).field true (index false)).e (probe (M-q.Q)) - estimate| > cap := by
  let v := ((base q M Y Z).field true (index false)).e (probe (M-q.Q))
  refine ⟨(estimate + cap + 1 - v) * (16/3), ?_⟩
  rw [increment]
  apply lt_of_lt_of_le _ (le_abs_self _)
  dsimp [v]
  linarith

theorem amplitude {x : X} (hx : box s x) (ha : |a| ≤ 1/8) :
    |pulse s a 0 x| ≤ 1/2 := by
  have sq {u : ℝ} (h : |u| ≤ 1) : u^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have small {u : ℝ} (h : |u| ≤ 1) : |1-u^2| ≤ 1 :=
    abs_le.mpr (by constructor <;> linarith only [sq h, sq_nonneg u])
  obtain ⟨ht,hr,hy,hz⟩ := hx
  have b : |1-3*(Slide.distance s x)^2| ≤ 2 :=
    abs_le.mpr (by constructor <;> linarith only [sq hr, sq_nonneg (Slide.distance s x)])
  have t : |(x 0)^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa using pow_le_pow_left₀ ht.1 ht.2 2
  change |width a x * ((x 0)^2 * BoxPulse.slope (Slide.distance s x))| ≤ _
  unfold width BoxPulse.slope
  simp only [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  calc
    _ ≤ (1:ℝ)/8 * 1 * 1 * (1 * (2 * 1 * 1 * 2)) := by
      have l := small hy
      have m := small hz
      have n := small hr
      gcongr
    _ = (1:ℝ)/2 := by norm_num

/-- Positive energies for *both* perturbed components on the entire closed box. -/
theorem positive {x : X} (hx : box (M-q.Q) x) (ha : |a| ≤ 1/8) (c i : Bool) :
    0 < ((other a q M Y Z).field c (index i)).e x := by
  let u := if i then -a else a
  have hu : |u| ≤ 1/8 := by cases i <;> simpa [u] using ha
  have lo := (abs_le.mp (amplitude _ _ hx hu)).1
  have ht := hx.1.1
  have hw : Slide.drift x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht])
  have hq : (Slide.drift x)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (show 0 ≤ Slide.drift x from (Real.exp_pos _).le) hw 2
  obtain ⟨h1,h2⟩ := abs_le.mp hx.2.1
  change 0 < (Slide.field (M-q.Q) c i).e x + pulse (M-q.Q) u 0 x / 1
  cases c <;> simp only [Slide.field, Slide.offset, Slide.sign, Bool.false_eq_true,
    if_false, if_true, div_one] <;> linarith only [lo, ht, hq, h1, h2]

/-- The gas label is untouched. Its laboratory Mach number is arbitrary
and nonnegative. The relative normal shock Mach number is strictly above one. -/
theorem mach_and_curl (t : ℝ) (hm : 0 ≤ M) :
    let p := other a q M Y Z
    let i : Label := .inl (.inl ())
    let x := Shock.event q M t
    let b := p.field false i
    Shock.mach b (p.entropy false i) x = M ∧
    (b.v x 0 - (M-q.Q)) / Shock.sound (b.ρ x) (p.entropy false i x) = q.Q ∧
    Shock.curl b x = ![0,Y,Z] ∧
    Shock.curl (p.field true i) x = ![0,Y/q.R,Z/q.R] := by
  obtain ⟨hl,hn,hc,hr,_⟩ := Shock.prescribed q M Y Z t hm
  exact ⟨hl, hn, hc, hr⟩

/-- A single normal Fourier residual on the sheet detects this entire mode. -/
theorem normal (x : X) (ht : x 0 = 1) (hr : Slide.distance s x = 0)
    (hy : x 2 = 0) (hz : x 3 = 0) :
    dx 1 (pulse s a 0) x = 2*a := by
  have d := along ((BoxPulse.regular s a 0).differentiable le_rfl x) 1
  have e := d.unique ((transverse a x 1 (.inr rfl)).mul
    (((Slide.coordinate x 1 0).pow 2).mul
      (slope_derivative (Slide.distance_rate s x 1))))
  rw [e]
  simp +decide [ray_zero, ht, hr, width, hy, hz, basis, Pi.single_apply]
  ring

def fourierError (p : Flow Bool Vec Label) (x : X) : ℝ :=
  let b := p.field true (index false)
  b.q x 0 + dx 1 b.e x

theorem fourier :
    fourierError (other a q M Y Z) (Shock.event q M 1) = 2*a := by
  let s := M-q.Q
  let x := Shock.event q M 1
  let b := Slide.field s true false
  obtain ⟨ht, hr, hy, hz⟩ := Shock.position q M 1
  have he : Slide.distance s x = 0 := by
    change Shock.event q M 1 1 - (M-q.Q) * Shock.event q M 1 0 = _
    rw [ht,hr, sub_self]
  have hv := normal s a x ht he hy hz
  have hv' : ((other a q M Y Z).field true (index false)).e =
      fun y => b.e y + pulse s a 0 y := by
    funext y
    change b.e y + pulse s a 0 y / 1 = _
    rw [div_one]
  have hl : dx 1 (fun y => b.e y + pulse s a 0 y) x =
      dx 1 b.e x + dx 1 (pulse s a 0) x := by
    unfold dx
    rw [(((Slide.energy_c1 s true false).differentiable le_rfl x).hasFDerivAt.add
      ((BoxPulse.regular s a 0).differentiable le_rfl x).hasFDerivAt).fderiv]
    rfl
  have hq := (same a q M Y Z (x := x) (.inr (.inl he)) true (index false)).2
  change ((other a q M Y Z).field true (index false)).q x 0 +
    dx 1 ((other a q M Y Z).field true (index false)).e x = _
  rw [hq, hv', hl, hv]
  change b.q x 0 + (dx 1 b.e x + 2*a) = _
  have h : b.q x 0 = -dx 1 b.e x := Slide.fourier s true false x 0
  rw [h]
  ring

theorem recovered :
    let x := probe (M-q.Q)
    let i := index false
    let p := other a q M Y Z
    (p.field true i).e x - ((base q M Y Z).field true i).e x =
      (3/32) * fourierError p (Shock.event q M 1) := by
  dsimp only
  rw [increment, fourier]
  ring

theorem zero_amplitude : other 0 q M Y Z = base q M Y Z := by
  have hz (c : Bool) (i : Label) : changeBy (M-q.Q) 0 c i = 0 := by
    rcases i with ((i|i)|i)
    · rfl
    · funext k x
      fin_cases k <;> simp [changeBy, pulse, width]
    · rfl
  simp only [other, ThermalCurrent.shift, ThermalCurrent.change, hz, Pi.zero_apply,
    zero_div, add_zero, zero_mul, sub_zero]

theorem eliminated :
    fourierError (other a q M Y Z) (Shock.event q M 1) = 0 ↔ other a q M Y Z = base q M Y Z := by
  constructor
  · rw [fourier]
    intro h
    have : a = 0 := by linarith
    rw [this, zero_amplitude]
  · intro h
    rw [h, ← zero_amplitude q M Y Z, fourier, mul_zero]

def energy (p : Flow Bool Vec Label) (s : ℝ) := (p.field true (index false)).e (probe s)

def allowed (q : Shock.Strength) (M Y Z ε b : ℝ) : Prop :=
  |b| ≤ 1/8 ∧ |fourierError (other b q M Y Z) (Shock.event q M 1)| ≤ ε

theorem allowed_iff (ε : ℝ) : allowed q M Y Z ε a ↔ |a| ≤ min (1/8) (ε/2) := by
  rw [allowed, fourier, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num), le_min_iff]
  constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h, by linarith only [k]⟩

/-- Sharp recovery from the common eight readings and a bound on the normal
Fourier defect, within the positive-energy family. Upper and adversarial lower
bounds are for the same interior observation point. -/
theorem minimax (ε : ℝ) (he : 0 ≤ ε) (φ : Scalar) (d : Readouts) :
    let radius : ℝ := (3/16) * min (1/8) (ε/2)
    let s := M-q.Q
    (∀ b, allowed q M Y Z ε b →
      |energy (other b q M Y Z) s - energy (base q M Y Z) s| ≤ radius) ∧
    (∀ predict : (Fin 8 → ℝ) → ℝ, ∃ b, allowed q M Y Z ε b ∧
      radius ≤ |energy (other b q M Y Z) s - predict ((other b q M Y Z).eight φ d)|) := by
  let r : ℝ := min (1/8) (ε/2)
  have hr : 0 ≤ r := le_min (by norm_num) (by positivity)
  have val (b : ℝ) : energy (other b q M Y Z) (M-q.Q) =
      energy (base q M Y Z) (M-q.Q) + b * (3/16) := increment b q M Y Z true
  dsimp only
  constructor
  · intro b hb
    rw [val, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3/16), mul_comm]
    exact mul_le_mul_of_nonneg_left ((allowed_iff _ _ _ _ _ _).mp hb) (by norm_num)
  · intro predict
    let z := predict ((base q M Y Z).eight φ d)
    rcases le_total z (energy (base q M Y Z) (M-q.Q)) with h|h
    · refine ⟨r, (allowed_iff _ _ _ _ _ _).mpr (by rw [abs_of_nonneg hr]), ?_⟩
      rw [val, (indistinguishable r q M Y Z φ d).2.2]
      apply le_trans _ (le_abs_self _)
      dsimp [z, r] at h ⊢
      linarith only [h]
    · refine ⟨-r, (allowed_iff _ _ _ _ _ _).mpr (by rw [abs_neg, abs_of_nonneg hr]), ?_⟩
      rw [val, (indistinguishable (-r) q M Y Z φ d).2.2]
      apply le_trans _ (neg_le_abs _)
      dsimp [z, r] at h ⊢
      linarith only [h]

end Kasumi.General.Twins
#print axioms Kasumi.General.Twins.regular
#print axioms Kasumi.General.Twins.divergence_free
#print axioms Kasumi.General.Twins.cancel
#print axioms Kasumi.General.Twins.boundary
#print axioms Kasumi.General.Twins.density
#print axioms Kasumi.General.Twins.traces
#print axioms Kasumi.General.Twins.same
#print axioms Kasumi.General.Twins.increment
#print axioms Kasumi.General.Twins.location
#print axioms Kasumi.General.Twins.preserves
#print axioms Kasumi.General.Twins.indistinguishable
#print axioms Kasumi.General.Twins.local_test
#print axioms Kasumi.General.Twins.family
#print axioms Kasumi.General.Twins.no_uniform_bound
#print axioms Kasumi.General.Twins.amplitude
#print axioms Kasumi.General.Twins.positive
#print axioms Kasumi.General.Twins.mach_and_curl
#print axioms Kasumi.General.Twins.normal
#print axioms Kasumi.General.Twins.fourier
#print axioms Kasumi.General.Twins.recovered
#print axioms Kasumi.General.Twins.zero_amplitude
#print axioms Kasumi.General.Twins.eliminated
#print axioms Kasumi.General.Twins.allowed_iff
#print axioms Kasumi.General.Twins.minimax
