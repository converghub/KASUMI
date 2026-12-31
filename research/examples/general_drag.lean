import GeneralActive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Supplement to WP 42. An interactive gas, liquid and viscoelastic solid
mixture with complete pair drag. All eight carriers can exchange momentum.
The common velocity used in the energy transfer is their arithmetic mean.
The layer index y is transported because the second velocity vanishes.
Only the interaction *law*, not the force on a specific carrier, is held
fixed across observations. Any background joined below remains separate. -/
noncomputable section
namespace Kasumi.General.Layered
open Coupled Finset MeasureTheory
open Hidden (I slope modulus)

structure Material where
  μ : ℝ → ℝ
  κ : ℝ → ℝ
  viscosity : ContDiff ℝ 1 μ
  exchange : ContDiff ℝ 1 κ
  positive : ∀ y, 0 < μ y
  active : ∀ y, 0 < κ y
  slopeLaw : ∀ y, HasDerivAt μ (2 * κ y * y) y

/-- The viscosity profile is constructed for any strictly positive C¹
drag profile. There is no independent choice of the two profiles. -/
def material (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k) (hp : ∀ y, 0 < k y)
    (a : ℝ) (ha : 0 < a) : Material := by
  let f := fun y => 2 * k y * y
  have hc : Continuous f := (continuous_const.mul hk.continuous).mul continuous_id
  let u := fun y => a + ∫ s in (0:ℝ)..y, f s
  have hu (y : ℝ) : HasDerivAt u (f y) y :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add a
  refine ⟨u,k,?_,hk,?_,hp,hu⟩
  · exact contDiff_one_iff_deriv.mpr ⟨fun y => (hu y).differentiableAt,
      (funext fun y => (hu y).deriv).symm ▸ hc⟩
  intro y
  refine add_pos_of_pos_of_nonneg ha ?_
  rcases le_total 0 y with h|h
  · exact intervalIntegral.integral_nonneg h fun z hz =>
      mul_nonneg (mul_nonneg zero_le_two (hp _).le) hz.1
  rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg h fun z hz =>
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (hp _).le) hz.2)

variable (m : Material) (G a U : ℝ) (x : X)

def heating (y : ℝ) := m.μ y + 2 * m.κ y * y^2

def field : Bulk.Field :=
  { Shear.field G a U with
    e := fun z => 1 + a^2 * heating m (z 2) * z 0
    τ := fun z i j => m.μ (z 2) * (Shear.field G a U).τ z i j }

def force : Vec := fun i => if i = 0 then -2 * m.κ (x 2) * a * x 2 else 0

def point : Bulk.Point := ⟨field m G a U, x, force m a x, U * force m a x 0⟩

theorem positive (ht : 0 ≤ x 0) : 0 < (field m G a U).e x := by
  have := m.positive (x 2)
  have := m.active (x 2)
  simp only [field, heating]
  positivity

theorem viscous : (point m G a U x).viscous = m.μ (x 2) * a^2 := by
  rw [← Shear.viscous G a U x]
  change contract (fun i j => m.μ (x 2) * (Shear.field G a U).τ x i j)
    ((Shear.field G a U).grad x) = _ * contract _ _
  simp only [contract, mul_sum, mul_assoc, Shear.point]

def scale (i : Axis) (k : Slot) : ℝ :=
  Fin.cases (0 : ℝ) (fun j => shearGrad i j + shearGrad j i) k

theorem impulse_change (i : Axis) (k : Slot) :
    (field m G a U).momentum i k x = (Shear.field G a U).momentum i k x -
      (m.μ (x 2) - 1) * a * scale i k := by
  cases k using Fin.cases with
  | zero => simp [Bulk.Field.momentum, Bulk.Field.traction, scale, field, Bulk.Field.mass]
  | succ j =>
    simp only [Bulk.Field.momentum, Bulk.Field.traction, Bulk.Field.stress,
      Bulk.Field.mass, Fin.cases_succ, scale, field, Shear.field]
    ring

theorem thermal_change (k : Slot) :
    (field m G a U).thermal k x = (Shear.field G a U).thermal k x +
      (Shear.field G a U).mass k x * (a^2 * (heating m (x 2) - 1) * x 0) := by
  change (Shear.field G a U).mass k x * _ + _ = _
  simp only [Bulk.Field.thermal, Bulk.Field.mass, field, Shear.field]
  ring

theorem impulse_c1 (i : Axis) (k : Slot) :
    ContDiff ℝ 1 ((field m G a U).momentum i k) := by
  rw [show (field m G a U).momentum i k = _ from
    funext (fun z => impulse_change m G a U z i k)]
  exact (Shear.momentum_c1 G a U i k).sub
    ((((m.viscosity.comp (contDiff_apply ℝ ℝ (2 : Slot))).sub
      contDiff_const).mul contDiff_const).mul contDiff_const)

theorem heating_c1 : ContDiff ℝ 1 (heating m) := by
  exact m.viscosity.add ((contDiff_const.mul m.exchange).mul (contDiff_id.pow 2))

theorem thermal_c1 (k : Slot) : ContDiff ℝ 1 ((field m G a U).thermal k) := by
  rw [show (field m G a U).thermal k = _ from funext (fun z => thermal_change m G a U z k)]
  exact (Shear.thermal_c1 G a U k).add ((Shear.mass_c1 G a U k).mul
    ((contDiff_const.mul (((heating_c1 m).comp (contDiff_apply ℝ ℝ (2 : Slot))).sub
      contDiff_const)).mul (contDiff_apply ℝ ℝ (0 : Slot))))

theorem total_change (k : Slot) :
    (field m G a U).total k x = (Shear.field G a U).total k x +
      ((field m G a U).thermal k x - (Shear.field G a U).thermal k x) -
      (m.μ (x 2) - 1) * a * scale 0 k * (U + a * x 2) := by
  simp only [Bulk.Field.total, Fin.sum_univ_three, impulse_change]
  simp only [field, Bulk.Field.mass, Bulk.Field.kinetic, Shear.field,
    show (1 : Axis) ≠ 0 by decide, show (2 : Axis) ≠ 0 by decide, if_true, if_false]
  ring

theorem total_c1 (k : Slot) : ContDiff ℝ 1 ((field m G a U).total k) := by
  rw [show (field m G a U).total k = _ from funext (fun z => total_change m G a U z k)]
  exact ((Shear.total_c1 G a U k).add ((thermal_c1 m G a U k).sub
    (Shear.thermal_c1 G a U k))).sub
    (((((m.viscosity.comp (contDiff_apply ℝ ℝ (2 : Slot))).sub
      contDiff_const).mul contDiff_const).mul contDiff_const).mul (Shear.velocity_c1 G a U 0))

theorem impulse (i : Axis) : divergence ((field m G a U).momentum i) x = force m a x i := by
  have eq (k : Slot) : dx k ((field m G a U).momentum i k) x =
      dx k ((Shear.field G a U).momentum i k) x -
      (2 * m.κ (x 2) * x 2 * basis k 2) * a * scale i k := by
    apply (along ((impulse_c1 m G a U i k).differentiable le_rfl x) k).unique
    have d : HasDerivAt (fun s => m.μ (ray k x s 2)) (2*m.κ (x 2)*x 2*basis k 2) 0 := by
      have c := (m.slopeLaw (x 2 + (0:ℝ) * basis k 2)).comp (0:ℝ)
        (((hasDerivAt_id' (0:ℝ)).mul_const (basis k 2)).const_add (x 2))
      simpa [Function.comp_def, ray] using c
    simp_rw [impulse_change]
    exact (along ((Shear.regular G a U x).p i k) k).sub
      (((d.sub_const 1).mul_const a).mul_const (scale i k))
  unfold divergence
  simp only [eq, sum_sub_distrib]
  rw [show ∑ k, dx k ((Shear.field G a U).momentum i k) x = 0 from Shear.impulse G a U x i]
  have s : scale i 2 = if i = 0 then 1 else 0 := by
    change shearGrad i 1 + shearGrad 1 i = _
    simp [shearGrad]
  simp +decide [force, s, basis, Pi.single_apply, Fin.sum_univ_succ]
  split <;> ring

theorem rate : (point m G a U x).thermalRate = a^2 * heating m (x 2) := by
  change divergence (field m G a U).thermal x = _
  unfold divergence
  rw [Fin.sum_univ_succ]
  have hs (j : Axis) : dx j.succ ((field m G a U).thermal j.succ) x = 0 := by
    refine Coupled.Shear.unchanged ((thermal_c1 m G a U _).differentiable le_rfl x) ?_
    intro s
    simp only [Bulk.Field.thermal, Bulk.Field.mass, Fin.cases_succ]
    fin_cases j <;> simp +decide [field, Shear.field, ray, basis, Pi.single_apply]
  simp only [hs, sum_const_zero, add_zero]
  apply (along ((thermal_c1 m G a U 0).differentiable le_rfl x) 0).unique
  simpa [Bulk.Field.thermal, Bulk.Field.mass, field, Shear.field, ray, basis, Pi.single_apply] using
    ((((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).const_mul (a^2 * heating m (x 2))).const_add 1)

theorem laws : (point m G a U x).Laws := by
  have r := Shear.regular G a U x
  have hr : (field m G a U).Regular x :=
    ⟨r.potential, r.velocity, r.deform, r.m,
      fun i k => (impulse_c1 m G a U i k).differentiable le_rfl x,
      fun k => (thermal_c1 m G a U k).differentiable le_rfl x⟩
  refine Bulk.Point.laws_of_heat hr one_pos (Shear.continuity G a U x)
    (impulse m G a U x) (Shear.piola G a U x) (Shear.kinematics G a U x) ?_
  rw [rate, viscous, show (point m G a U x).compression = 0 from Shear.compression G a U x]
  simp +decide [point, Bulk.dot, Bulk.Point.velocity, force, field, Shear.field,
    Fin.sum_univ_three, heating]
  ring

variable (b c : ℝ) (i : I)
def mix (i : I) := field m (modulus i.1) (slope b c i) U
def transfer (i j : I) : Vec :=
  fun k => m.κ (x 2) / 4 * ((mix m U b c j).v x k - (mix m U b c i).v x k)

theorem reaction : Paired (transfer m U x b c) := by
  intro j l k
  unfold transfer
  ring

theorem drag_work (j : I) :
    workAt (transfer m U x b c) (fun l => (mix m U b c l).v x) i j =
      m.κ (x 2) / 4 * ((slope b c j - slope b c i)*x 2)^2 := by
  simp +decide [workAt, transfer, mix, field, Shear.field, Fin.sum_univ_three]
  ring

theorem mean :
    (∑ l, (mix m U b c l).v x 0) / 8 = U := by
  simp +decide [mix, field, Shear.field, Hidden.slope, Fintype.sum_prod_type,
    Fin.sum_univ_four, Fintype.sum_bool]
  ring

theorem net : actionAt (transfer m U x b c) i = force m (slope b c i) x := by
  funext j
  by_cases h : j = 0
  · subst j
    simp only [actionAt, transfer, force, if_true, ← mul_sum, sum_sub_distrib,
      sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    have he := mean m U x b c
    rw [div_eq_iff (by norm_num : (8 : ℝ) ≠ 0)] at he
    rw [he]
    simp [mix, field, Shear.field]
    ring
  · simp [actionAt, transfer, mix, field, Shear.field, h, force]

theorem exchange_heat :
    dragAt (transfer m U x b c) (fun l => (mix m U b c l).v x) =
      8 * (b^2+c^2) * m.κ (x 2) * (x 2)^2 := by
  rw [drag_formula (reaction m U x b c)]
  simp only [net]
  simp +decide [Bulk.dot, mix, field, Shear.field, force, Hidden.slope, Fintype.sum_prod_type,
    Fin.sum_univ_four, Fin.sum_univ_three, Fintype.sum_bool]
  ring

/-- The two zero-modulus carriers share a barotropic pressure law. -/
def phase (l : I) : Phase :=
  if Hidden.solid l then .solid else if l.2 then .gas else .liquid

theorem gas_solid_exchange :
    phase (0,true) = .gas ∧ phase (3,false) = .solid ∧
    workAt (transfer m U x b c) (fun l => (mix m U b c l).v x) (0,true) (3,false) =
      m.κ (x 2) * (b*x 2)^2 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [drag_work]
  simp +decide [Hidden.slope]
  ring

theorem liquid_solid_exchange :
    phase (0,false) = .liquid ∧ phase (3,true) = .solid ∧
    workAt (transfer m U x b c) (fun l => (mix m U b c l).v x) (0,false) (3,true) =
      m.κ (x 2) * (b*x 2)^2 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [drag_work]
  simp +decide [Hidden.slope]
  ring

variable {b c d e : ℝ}

/-- Individual currents change by cubic polynomials in the shear rate.
Pairing opposite rates removes the odd degrees, including energy flux. -/
theorem shift {J : Bulk.Field → ℝ} (h : b^2+c^2 = d^2+e^2)
    (prev : (∑ l, J (Hidden.mix b c U l)) = ∑ l, J (Hidden.mix d e U l))
    (K : ℝ)
    (test : ∀ G a : ℝ,
      J (field m G a U) - J (Shear.field G a U) +
      (J (field m G (-a) U) - J (Shear.field G (-a) U)) = K * a^2) :
    (∑ l, J (mix m U b c l)) = ∑ l, J (mix m U d e l) := by
  have add (v w : ℝ) :
      (∑ l, J (mix m U v w l)) - (∑ l, J (Hidden.mix v w U l)) = 2 * K * (v^2+w^2) := by
    rw [← sum_sub_distrib, Fintype.sum_prod_type, Fin.sum_univ_four]
    simp only [Fintype.sum_bool]
    let δ (g a : ℝ) := J (field m g a U) - J (Shear.field g a U)
    change δ 0 v + δ 0 (-v) + (δ 1 w + δ 1 (-w)) + (δ 1 w + δ 1 (-w)) +
      (δ 2 v + δ 2 (-v)) = _
    unfold δ
    rw [test, test, test]
    ring
  have v := add b c
  rw [prev, h] at v
  exact sub_left_inj.mp (v.trans (add d e).symm)

theorem mass_weight (k : Slot) :
    ∃ α β : ℝ, ∀ G a, (Shear.field G a U).mass k x = α + a * β := by
  cases k using Fin.cases with
  | zero => exact ⟨1, 0, fun _ _ => by simp [Bulk.Field.mass, Shear.field]⟩
  | succ j =>
    by_cases hj : j = 0
    · exact ⟨U, x 2, fun _ _ => by subst j; exact one_mul _⟩
    · exact ⟨0, 0, fun _ _ => by simp [Bulk.Field.mass, Shear.field, hj]⟩

theorem same (h : b^2+c^2=d^2+e^2) :
    Hidden.observe (mix m U b c) = Hidden.observe (mix m U d e) := by
  have old := Hidden.same U h
  apply Hidden.Reading.ext
  · have h0 := congrArg Hidden.Reading.mass old
    exact h0
  · funext j k z
    refine shift m U (J := fun f => f.momentum j k z) h
      (congrArg (fun y => y.momentum j k z) old) 0 ?_
    intro g r
    simp only [impulse_change]
    ring
  · funext k z
    obtain ⟨α,β,v⟩ := mass_weight U z k
    refine shift m U (J := fun f => f.thermal k z) h
      (congrArg (fun y => y.thermal k z) old) (2 * α * (heating m (z 2) - 1) * z 0) ?_
    intro g r
    simp only [thermal_change, v]
    ring
  · funext k z
    obtain ⟨α,β,v⟩ := mass_weight U z k
    refine shift m U (J := fun f => f.total k z) h (congrArg (fun y => y.total k z) old)
      (2 * α * (heating m (z 2) - 1) * z 0 - 2 * (m.μ (z 2) - 1) * scale 0 k * z 2) ?_
    intro g r
    simp only [total_change, thermal_change, v]
    ring
  · have h0 := congrArg Hidden.Reading.column old
    exact h0
  · have h0 := congrArg Hidden.Reading.evolution old
    exact h0
  · have h0 := congrArg Hidden.Reading.pairMass old
    exact h0
  · have h0 := congrArg Hidden.Reading.pairColumn old
    exact h0
  · have h0 := congrArg Hidden.Reading.pairEvolution old
    exact h0

variable {C E : Type*} [MeasurableSpace E] (g : Geometry C E) (b c : ℝ)

def flow : Flow C E I where
  geo := g
  field _ := mix m U b c
  phase _ := phase
  transfer _ z := transfer m U z b c
  input _ z j := U * force m (slope b c j) z 0
  entropy _ j := Hidden.entropy (mix m U b c j)
  mode _ _ := .through

variable (s : C)

theorem at_point :
    (flow m U g b c).atPoint s x i = point m (modulus i.1) (slope b c i) U x := by
  simp only [Flow.atPoint, flow, net, point, mix]

theorem inside : Interior (flow m U g b c) s x := by
  constructor
  · intro j
    rw [at_point]
    exact laws _ _ _ _ _
  · intro j
    rw [at_point, viscous]
    exact mul_nonneg (m.positive _).le (sq_nonneg _)
  · exact reaction _ _ _ _ _
  · intro j l
    change 0 ≤ workAt (transfer m U x b c) (fun k => (mix m U b c k).v x) j l
    rw [drag_work]
    exact mul_nonneg (div_nonneg (m.active _).le (by norm_num)) (sq_nonneg _)
  · have z := cancel_pairs (reaction m U x b c) 0
    simp only [net] at z
    simp only [flow, ← mul_sum, z, mul_zero]

theorem densities :
    let p := flow m U g b c
    p.compression s x = 0 ∧
    p.drag s x = 8*(b^2+c^2)*m.κ (x 2)*(x 2)^2 ∧
    p.visc false s x = 2*b^2*m.μ (x 2) ∧
    p.visc true s x = (2*b^2+4*c^2)*m.μ (x 2) := by
  have cp (j : I) : ((flow m U g b c).atPoint s x j).compression = 0 :=
    Shear.compression (modulus j.1) (slope b c j) U x
  have v (k : Bool) : (flow m U g b c).visc k s x =
      loss (Hidden.trial b c U x) Hidden.solid k * m.μ (x 2) := by
    have hl (j : I) : (flow m U g b c).solid s j = Hidden.solid j := by
      cases hh : Hidden.solid j <;> cases hj : j.2 <;> simp [Flow.solid, flow, phase, hh, hj]
    simp only [Flow.visc, loss, hl, at_point, viscous, Hidden.mix_viscous, sum_mul]
    apply sum_congr rfl
    intro j _
    split <;> simp [mul_comm]
  refine ⟨?_, exchange_heat m U x b c, ?_, ?_⟩
  · simp [Flow.compression, cp]
  · rw [v, Hidden.mix_fluid]
  · rw [v, Hidden.mix_solid]

theorem sheets :
    let p := flow m U g b c
    p.press = (fun _ => 0) ∧ p.shock = (fun _ => 0) ∧ p.slip = (fun _ => 0) := by
  refine ⟨funext fun z => ?_, funext fun z => ?_, funext fun z => ?_⟩ <;>
    simp [Flow.press, Flow.shock, Flow.slip, Flow.face, flow,
      Face.Pair.compression, Face.Pair.shock, Face.Pair.slip]

theorem regular : RegularCurrents (flow m U g b c) :=
  ⟨fun j _ k => Shear.mass_c1 (modulus j.1) (slope b c j) U k,
   fun j l _ k => impulse_c1 m (modulus j.1) (slope b c j) U l k,
   fun j _ k => total_c1 m (modulus j.1) (slope b c j) U k,
   fun j _ k => thermal_c1 m (modulus j.1) (slope b c j) U k,
   fun j l _ k => Shear.column_c1 (modulus j.1) (slope b c j) U l k,
   fun j l r _ k => Shear.evolution_c1 (modulus j.1) (slope b c j) U l r k⟩

variable {φ : Scalar}

theorem finite (t : Test g.zone φ) : FiniteHeat (flow m U g b c) φ := by
  have ok {f : Scalar} (hf : ContDiff ℝ 1 f) :
      g.bulkOK φ (fun _ => f) := by
    have h := t.product hf
    exact fun _ => (h.smooth.continuous.integrable_of_hasCompactSupport
      (μ := volume) h.compact).restrict
  have hg : (flow m U g b c).geo = g := rfl
  obtain ⟨pr,sh,sl⟩ := sheets m U g b c
  have d := fun s z => densities m U z g b c s
  constructor
  · simp [Geometry.bulkOK, fun s z => (d s z).1]
  · simp only [hg, Geometry.bulkOK, fun s z => (d s z).2.1]
    exact ok ((contDiff_const.mul (m.exchange.comp
      (contDiff_apply ℝ ℝ (2 : Slot)))).mul ((contDiff_apply ℝ ℝ (2 : Slot)).pow 2))
  · intro k
    cases k
    · simp only [hg, Geometry.bulkOK, fun s z => (d s z).2.2.1]
      exact ok (contDiff_const.mul (m.viscosity.comp (contDiff_apply ℝ ℝ (2 : Slot))))
    · simp only [hg, Geometry.bulkOK, fun s z => (d s z).2.2.2]
      exact ok (contDiff_const.mul (m.viscosity.comp (contDiff_apply ℝ ℝ (2 : Slot))))
  all_goals simp [Geometry.areaOK, pr, sh, sl]

theorem thermodynamics (ht : 0 ≤ x 0) :
    let f := mix m U b c i
    f.e x = Hidden.caloric (f.ρ x) (Hidden.entropy f x) ∧
    f.pressure x = Hidden.pressure (f.ρ x) (Hidden.entropy f x) ∧
    f.e x = Hidden.temperature (f.ρ x) (Hidden.entropy f x) ∧ jac (f.F x) = 1 := by
  have hp : 0 < (mix m U b c i).e x := positive _ _ _ _ _ ht
  refine ⟨?_, ?_, ?_, Shear.orientation (modulus i.1) (slope b c i) U x⟩
  · rw [Hidden.caloric, Hidden.entropy, Real.exp_log hp, show (mix m U b c i).ρ x = 1 by rfl,
      Real.log_one, zero_add]
  · rw [Hidden.pressure_eq]
    rfl
  · rw [Hidden.temperature_eq, Hidden.entropy, Real.exp_log hp]

variable {J : Type*} [Fintype J] (p : Flow C E J)

def joined := p.join (flow m U p.geo b c)

variable [Fintype C] {p}

theorem admissible [Nonempty J] (h : Admissible p φ) :
    Admissible (flow m U p.geo b c) φ := by
  refine ⟨⟨h.localLaws.geometry, h.localLaws.cover, regular _ _ _ _ _, ?_, ?_⟩,
    ⟨fun _ _ => Filter.Eventually.of_forall fun _ => sub_self _,
     fun _ _ _ => Filter.Eventually.of_forall fun _ => sub_self _⟩, h.test,
    finite m U p.geo b c h.test⟩
  · exact fun _ => Filter.Eventually.of_forall fun _ => inside _ _ _ _ _ _ _
  · filter_upwards [h.localLaws.transmission] with z hz
    exact fun _ => ⟨one_pos, one_pos, (hz (Classical.arbitrary J)).unit, rfl⟩

theorem weak [Nonempty J] (h : Admissible p φ) :
    let f := joined m U b c p
    Admissible f φ ∧ WeakSystem f φ := by
  have a := joined_admissible p (flow m U p.geo b c) rfl h (admissible m U b c h)
  exact ⟨a, weak_system a.localLaws a.traces a.test a.finite⟩

def weight (ψ : Scalar) : Scalar := fun z => m.μ (z 2) * ψ z

omit [Fintype C] in
theorem weight_test (h : Test g.zone φ) : Test g.zone (weight m φ) :=
  h.product (m.viscosity.comp (contDiff_apply ℝ ℝ (2 : Slot)))

theorem tested_add (f l : C → Scalar) (hf : g.bulkOK φ f) (hl : g.bulkOK φ l) :
    g.body φ (fun s z => f s z + l s z) = g.body φ f + g.body φ l := by
  simp only [Geometry.body, ← sum_add_distrib, add_mul]
  exact sum_congr rfl fun j _ => integral_add (hf j) (hl j)

theorem shift_heat (h : Admissible p φ) (k : Bool) :
    let w := p.geo.window (weight m φ)
    p.geo.body φ ((joined m U b c p).visc k) = p.geo.body φ (p.visc k) +
      (if k then 2*b^2 + 4*c^2 else 2*b^2) * w := by
  let q := flow m U p.geo b c
  let A := if k then 2*b^2 + 4*c^2 else 2*b^2
  have v : (joined m U b c p).visc k = fun u z => p.visc k u z + q.visc k u z :=
    funext fun u => funext fun z => (joined_bulk p q u z).2.2 k
  have va (u z) : (flow m U p.geo b c).visc k u z = A * m.μ (z 2) := by
    cases k
    · exact (densities m U z p.geo b c u).2.2.1
    · exact (densities m U z p.geo b c u).2.2.2
  dsimp only
  rw [v, tested_add p.geo _ _ (h.finite.visc k) ((finite m U p.geo b c h.test).visc k)]
  congr 1
  simp only [Geometry.body, Geometry.window, va, weight, A, mul_assoc, integral_const_mul, mul_sum]

theorem drag_lower (h : Admissible p φ) (n : ∀ z, 0 ≤ φ z) :
    p.geo.body φ p.drag ≤ p.geo.body φ (joined m U b c p).drag := by
  let q := flow m U p.geo b c
  have v : (joined m U b c p).drag = fun u z => p.drag u z + q.drag u z :=
    funext fun u => funext fun z => (joined_bulk p q u z).2.1
  rw [v, tested_add p.geo _ _ h.finite.drag (finite m U p.geo b c h.test).drag]
  apply le_add_of_nonneg_right
  exact sum_nonneg fun u _ => integral_nonneg fun z =>
    mul_nonneg (dragAt_nonneg (inside m U z p.geo b c u).dissipate) (n z)

omit [Fintype C] in
theorem surface (p : Flow C E J) :
    let a := joined m U b c p
    a.press = p.press ∧ a.shock = p.shock ∧ a.slip = p.slip := by
  let q := flow m U p.geo b c
  obtain ⟨pr, sh, sl⟩ := sheets m U p.geo b c
  have f := fun z => joined_surface p q rfl z
  exact ⟨funext fun z => ((f z).1.trans (by rw [pr, add_zero])),
    funext fun z => ((f z).2.1.trans (by rw [sh, add_zero])),
    funext fun z => ((f z).2.2.trans (by rw [sl, add_zero]))⟩

variable {b c}

omit [Fintype C] in
theorem equal (p : Flow C E J) (h : b^2+c^2=d^2+e^2) :
    (joined m U b c p).snapshot = (joined m U d e p).snapshot := by
  have y := same m U h
  have eq (L : Bulk.Field → Current)
      (hL : (fun k z => ∑ j, L (mix m U b c j) k z) =
            (fun k z => ∑ j, L (mix m U d e j) k z)) :
      (joined m U b c p).sumCurrent L = (joined m U d e p).sumCurrent L := by
    funext v k z
    simp only [Flow.sumCurrent, joined, Flow.join, flow, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    exact congrArg (_ + ·) (congrFun (congrFun hL k) z)
  unfold Flow.snapshot
  exact Prod.ext (eq Bulk.Field.mass (congrArg Hidden.Reading.mass y))
    (Prod.ext (funext fun j => eq (fun f => f.momentum j) (congrArg (fun q => q.momentum j) y))
    (Prod.ext (eq Bulk.Field.total (congrArg Hidden.Reading.total y))
    (Prod.ext (eq Bulk.Field.thermal (congrArg Hidden.Reading.thermal y))
    (Prod.ext (funext fun l => eq (fun f => f.column l) (congrArg (fun q => q.column l) y))
      (funext fun j => funext fun l => eq (fun f => f.evolution j l)
        (congrArg (fun q => q.evolution j l) y))))))

theorem indistinguishable (p : Flow C E J) (ψ : Scalar) (r : Readouts)
    (h : b^2+c^2=d^2+e^2) :
    let a := joined m U b c p
    let z := joined m U d e p
    a.snapshot = z.snapshot ∧ a.reversible ψ = z.reversible ψ ∧ a.outflow ψ = z.outflow ψ ∧
      ∀ j, j ≠ 2 → j ≠ 3 → a.eight ψ r j = z.eight ψ r j := by
  have y := equal m U p h
  have th := congrArg (fun v => v.2.2.2.1) y
  change (joined m U b c p).sumCurrent Bulk.Field.thermal =
    (joined m U d e p).sumCurrent Bulk.Field.thermal at th
  have ctr (k : Slot) : (joined m U b c p).term ψ k = (joined m U d e p).term ψ k := by
    rw [Flow.term, Flow.term, th]
    rfl
  have cp (u v : ℝ) : (joined m U u v p).compression = p.compression := by
    funext s x
    rw [joined, (joined_bulk _ _ _ _).1, (densities m U x p.geo u v s).1, add_zero]
  have dr : (joined m U b c p).drag = (joined m U d e p).drag := by
    funext s x
    rw [joined, joined, (joined_bulk p _ s x).2.1, (joined_bulk p _ s x).2.1,
      (densities m U x p.geo b c s).2.1, (densities m U x p.geo d e s).2.1, h]
  obtain ⟨p₁,a₁,l₁⟩ := surface m U b c p
  obtain ⟨p₂,a₂,l₂⟩ := surface m U d e p
  refine ⟨y, ?_, sum_congr rfl (fun j _ => ctr j.succ), ?_⟩
  · rw [Flow.reversible, Flow.reversible, cp, cp, p₁, p₂]
    rfl
  intro j h2 h3
  fin_cases j <;> simp +decide [Flow.eight, a₁, a₂, l₁, l₂, dr, Flow.growth, ctr] at h2 h3 ⊢
  all_goals rfl

def allocation (p : Flow C E J) (ψ : Scalar) (D u : ℝ) :=
  let V := p.geo.window (weight m ψ)
  joined m U (Real.sqrt (u/(2*V))) (Real.sqrt ((D-u)/(2*V))) p

/-- Arbitrary background, with a viscosity-weighted observation volume.
The connected constituents have the same aggregate currents and total
drag in every member. -/
theorem interval [Nonempty J] (h : Admissible p φ) (r : Readouts) {D : ℝ}
    (hw : 0 < p.geo.window (weight m φ)) :
    let f := allocation m U p φ D
    ∀ u ∈ Set.Icc 0 D,
      Admissible (f u) φ ∧ WeakSystem (f u) φ ∧
      (f u).eight φ r 2 = p.eight φ r 2 + u ∧
      (f u).eight φ r 3 = p.eight φ r 3 + 2*D-u ∧
      ∀ v ∈ Set.Icc 0 D,
        (f u).snapshot = (f v).snapshot ∧ (f u).reversible φ = (f v).reversible φ ∧
        (f u).outflow φ = (f v).outflow φ ∧
        ∀ j, j ≠ 2 → j ≠ 3 → (f u).eight φ r j = (f v).eight φ r j := by
  let V := p.geo.window (weight m φ)
  let A := fun u => Real.sqrt (u / (2*V))
  have sq (u : ℝ) (hu : 0 ≤ u) : 2 * (A u)^2 * V = u := by
    have w : 0 < V := hw
    rw [show (A u)^2 = u / (2*V) from Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have level (u : ℝ) (hu : u ∈ Set.Icc 0 D) :
      (A u)^2 + (A (D-u))^2 = D/(2*V) := by
    have w : 0 < V := hw
    have h1 := hu.1
    have h2 := sub_nonneg.mpr hu.2
    unfold A
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div]
    ring
  dsimp only
  intro u hu
  obtain ⟨a,k⟩ := weak m U (A u) (A (D-u)) h
  refine ⟨a,k,?_,?_,fun v hv =>
    indistinguishable m U p φ r ((level u hu).trans (level v hv).symm)⟩
  · change p.geo.body φ ((joined m U (A u) (A (D-u)) p).visc false) = _ + _
    rw [shift_heat m U _ _ h]
    exact congrArg _ (sq u hu.1)
  · change p.geo.body φ ((joined m U (A u) (A (D-u)) p).visc true) =
      p.geo.body φ (p.visc true) + 2*D-u
    rw [shift_heat m U _ _ h]
    change _ + (2*(A u)^2+4*(A (D-u))^2)*V = _
    linarith only [sq u hu.1, sq (D-u) (sub_nonneg.mpr hu.2)]

open scoped Topology

theorem off_axis {x : X} {φ : Scalar} (h : Continuous φ)
    (e : 0 < φ x) (hy : x 2 = 0) : ∃ z, 0 < φ z ∧ 0 < z 2 := by
  have c : Continuous (fun t => φ (ray 2 x t)) :=
    h.comp (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : 0 < φ (ray 2 x 0) := by simpa [ray] using e
  have w : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < φ (ray 2 x t) :=
    ((c.continuousAt.tendsto).eventually (eventually_gt_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,pt⟩ := (w.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
  exact ⟨_,ht,by simpa [ray, hy, basis] using pt⟩

omit [Fintype C] in
theorem active_window {x : X} (h : Test g.zone φ) (n : ∀ z, 0 ≤ φ z)
    (hx : 0 < φ x) (hy : x 2 = 0) :
    0 < ∫ z, weight m φ z ∧ 0 < ∫ z, m.κ (z 2) * (z 2)^2 * φ z := by
  obtain ⟨z,hz,hp⟩ := off_axis h.smooth.continuous hx hy
  have t := weight_test m g h
  have k := h.product (f := fun u => m.κ (u 2) * (u 2)^2)
    ((m.exchange.comp (contDiff_apply ℝ ℝ (2 : Slot))).mul
      ((contDiff_apply ℝ ℝ (2 : Slot)).pow 2))
  constructor
  · exact integral_pos_of_integrable_nonneg_nonzero (x := x) t.smooth.continuous
      (t.smooth.continuous.integrable_of_hasCompactSupport t.compact)
      (fun u => mul_nonneg (m.positive _).le (n u)) (mul_pos (m.positive _) hx).ne'
  · exact integral_pos_of_integrable_nonneg_nonzero (x := z) k.smooth.continuous
      (k.smooth.continuous.integrable_of_hasCompactSupport k.compact)
      (fun u => mul_nonneg (mul_nonneg (m.active _).le (sq_nonneg _)) (n u))
      (mul_pos (mul_pos (m.active _) (pow_pos hp _)) hz).ne'

theorem pair_integral (u : ℝ) (hu : u ≠ 0) {v : ℝ}
    (h : 0 < ∫ z, m.κ (z 2) * (z 2)^2 * φ z) :
    let w := fun (z : X) => workAt (transfer m U z u v) (fun i => (mix m U u v i).v z)
    0 < ∫ z, w z (0,true) (3,false) * φ z ∧
    0 < ∫ z, w z (0,false) (3,true) * φ z := by
  have k : 0 < ∫ z, m.κ (z 2) * (u*z 2)^2 * φ z := by
    have eq (z : X) :
        m.κ (z 2) * (u*z 2)^2 * φ z = u^2 * (m.κ (z 2) * (z 2)^2 * φ z) := by ring
    simp_rw [eq, integral_const_mul]
    exact mul_pos (sq_pos_of_ne_zero hu) h
  dsimp only
  simp_rw [fun z => (gas_solid_exchange m U z u v).2.2,
    fun z => (liquid_solid_exchange m U z u v).2.2]
  exact ⟨k,k⟩

abbrev State := Flow Bool Vec ((Unit ⊕ Bool) ⊕ I)

/-- Work on two actual gas-solid and liquid-solid edges in the added
eight-component system. They are independent of the side of the cut. -/
def exchange (f : State) (z : X) (l j : I) :=
  workAt (f.transfer false z) (fun i => (f.field false i).v z) (.inr l) (.inr j)

theorem continuum (q : Shock.Strength) (Y Z t : ℝ) (ht : 0 < t) (r : Readouts)
    {D : ℝ} (hd : 0 < D) :
    let p := Active.base q U Y Z
    ∃ ψ, (∀ z, 0 ≤ ψ z) ∧ tsupport ψ ⊆ Active.region q U ∧ ψ (Shock.event q U t) = 1 ∧
      0 < p.geo.window ψ ∧ 0 < p.geo.window (weight m ψ) ∧
      let f := fun u => allocation m U p ψ (3*D) (D+u)
      ∀ u ∈ Set.Icc 0 D, Admissible (f u) ψ ∧ WeakSystem (f u) ψ ∧
        (∀ j, physical j → 0 < (f u).eight ψ r j) ∧
        0 < (∫ z, exchange (f u) z (0,true) (3,false) * ψ z) ∧
        0 < (∫ z, exchange (f u) z (0,false) (3,true) * ψ z) ∧
        (f u).eight ψ r 2 = 2*p.geo.window ψ + D + u ∧
        (f u).eight ψ r 3 = 5*D-u ∧
        ∀ v ∈ Set.Icc 0 D, (f u).snapshot = (f v).snapshot ∧
          (f u).reversible ψ = (f v).reversible ψ ∧ (f u).outflow ψ = (f v).outflow ψ ∧
          ∀ j, j ≠ 2 → j ≠ 3 → (f u).eight ψ r j = (f v).eight ψ r j := by
  let p := Active.base q U Y Z
  obtain ⟨ψ,h,n,hs,e,w,lit⟩ := Active.sample q U Y Z t ht
  have ep : 0 < ψ (Shock.event q U t) := e.symm ▸ one_pos
  obtain ⟨W,H⟩ := active_window m p.geo h.test n ep (Shock.position q U t).2.2.1
  have wt := weight_test m p.geo h.test
  have vol : 0 < p.geo.window (weight m ψ) := by
    rw [show p.geo.window (weight m ψ) = ∫ z, weight m ψ z from
      Shock.weight_integral (Shock.profile q Y Z) (U-q.Q) q wt]
    exact W
  have valid (u : ℝ) (hu : u ∈ Set.Icc 0 D) : D+u ∈ Set.Icc 0 (3*D) :=
    ⟨add_nonneg hd.le hu.1, by linarith only [hu.2,hd]⟩
  refine ⟨ψ,n,hs,e,w,vol,fun u hu => ?_⟩
  let B := Real.sqrt ((D+u)/(2*p.geo.window (weight m ψ)))
  let C := Real.sqrt ((3*D-(D+u))/(2*p.geo.window (weight m ψ)))
  let a := joined m U B C p
  have bp : 0 < B := Real.sqrt_pos_of_pos
    (div_pos (add_pos_of_pos_of_nonneg hd hu.1) (mul_pos zero_lt_two vol))
  obtain ⟨hf,hk,hf₂,hf₃,he⟩ := interval m U h r vol _ (valid u hu)
  obtain ⟨g,l⟩ := pair_integral m U B bp.ne' (v := C) H
  have fv := (Active.channels q U Y Z).2.2.2
  have p₂ : p.eight ψ r 2 = 2*p.geo.window ψ := by
    change p.geo.body ψ (p.visc false) = _
    rw [fv false]
    exact Slide.fluid_heat _
  have p₃ : p.eight ψ r 3 = 0 := by
    change p.geo.body ψ (p.visc true) = _
    rw [fv true]
    exact Slide.solid_heat _
  have f₂ : a.eight ψ r 2 = 2*p.geo.window ψ + D+u :=
    hf₂.trans (by rw [p₂, add_assoc])
  have f₃ : a.eight ψ r 3 = 5*D-u :=
    hf₃.trans (by rw [p₃]; ring)
  refine ⟨hf,hk,?_,g,l,f₂,f₃,fun v hv => he _ (valid v hv)⟩
  have L : 0 < p.geo.window ψ := w
  obtain ⟨_,sh,sl⟩ := surface m U B C p
  have h₀ : 0 < a.eight ψ r 0 := by
    change 0 < p.geo.sheet ψ a.shock
    rw [sh]
    exact lit.1
  have h₁ : 0 < a.eight ψ r 1 := lit.2.1.trans_le (drag_lower m U B C h n)
  have h₂ : 0 < a.eight ψ r 2 := f₂.symm ▸ by linarith only [L,hd,hu.1]
  have h₃ : 0 < a.eight ψ r 3 := f₃.symm ▸ by linarith only [hd,hu.2]
  have h₄ : 0 < a.eight ψ r 4 := by
    change 0 < p.geo.sheet ψ a.slip
    rw [sl]
    exact lit.2.2.2
  intro j hj
  change 0 < a.eight ψ r j
  fin_cases j <;> first | assumption | simp +decide [physical] at hj

/-- A survey may contain any number of readings, including none. Errors
are deterministic and independent in the sense of a product of intervals. -/
def Recover {S : Type*} (D B : ℝ) (ε : S → ℝ) (sense : S → ℝ → ℝ)
    (target : ℝ → Fin 8 → ℝ) : Prop :=
  ∃ g : (S → ℝ) → Fin 8 → ℝ, ∀ u ∈ Set.Icc 0 D, ∀ y : S → ℝ,
    (∀ j, |y j - sense j u| ≤ ε j) → ∀ i, |g y i - target u i| ≤ B

theorem survey {S : Type*} {D : ℝ} (hd : 0 ≤ D) (B : ℝ)
    (ε k : S → ℝ) (he : ∀ j, 0 ≤ ε j)
    (sense : S → ℝ → ℝ) (target : ℝ → Fin 8 → ℝ)
    (gain : ∀ j u v, u ∈ Set.Icc 0 D → v ∈ Set.Icc 0 D →
      |sense j u - sense j v| = k j * |u-v|)
    (iso : ∀ u v, u ∈ Set.Icc 0 D → v ∈ Set.Icc 0 D →
      |target u 2 - target v 2| = |u-v| ∧ ∀ i, |target u i - target v i| ≤ |u-v|) :
    Recover D B ε sense target ↔
      ∀ d ∈ Set.Icc 0 D, (∀ j, k j*d ≤ 2*ε j) → d ≤ 2*B := by
  have hz : (0 : ℝ) ∈ Set.Icc 0 D := ⟨le_rfl, hd⟩
  constructor
  · rintro ⟨g,hg⟩ d hδ ha
    let y := fun j => (sense j d + sense j 0)/2
    have h (j : S) : |sense j d - sense j 0| ≤ 2*ε j := by
      rw [gain j d 0 hδ hz, sub_zero, abs_of_nonneg hδ.1]
      exact ha j
    have u := hg d hδ y (fun j => by
      unfold y
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp (h j)).1, (abs_le.mp (h j)).2]) 2
    have v := hg 0 hz y (fun j => by
      unfold y
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp (h j)).1, (abs_le.mp (h j)).2]) 2
    have a := (iso d 0 hδ hz).1
    rw [sub_zero, abs_of_nonneg hδ.1] at a
    rw [← a, abs_le]
    constructor <;> linarith only [(abs_le.mp u).1, (abs_le.mp u).2,
      (abs_le.mp v).1, (abs_le.mp v).2]
  intro cost
  have hb : 0 ≤ B := by
    have r := cost 0 hz (fun j => by rw [mul_zero]; exact mul_nonneg zero_le_two (he j))
    linarith only [r]
  let A := fun y : S → ℝ => {u | u ∈ Set.Icc 0 D ∧ ∀ j, |y j-sense j u| ≤ ε j}
  let z := fun y => max 0 (sSup (A y) - B)
  refine ⟨fun y => target (z y), fun u hu y hy i => ?_⟩
  have a : u ∈ A y := ⟨hu,hy⟩
  have up : sSup (A y) ≤ D := csSup_le ⟨_,a⟩ (fun _ h => h.1.2)
  have low : u ≤ sSup (A y) := le_csSup ⟨D,fun _ h => h.1.2⟩ a
  have lim : sSup (A y) ≤ 2*B+u := by
    apply csSup_le ⟨_,a⟩
    intro v hv
    have w : |v-u| ≤ D := abs_le.mpr (by
      constructor <;> linarith only [hu.1, hu.2, hv.1.1, hv.1.2])
    have ne (j : S) : k j * |v-u| ≤ 2*ε j := by
      rw [← gain j v u hv.1 hu, abs_le]
      constructor <;> linarith only [(abs_le.mp (hy j)).1, (abs_le.mp (hy j)).2,
        (abs_le.mp (hv.2 j)).1, (abs_le.mp (hv.2 j)).2]
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans (cost _ ⟨abs_nonneg _,w⟩ ne))
  have hzy : z y ∈ Set.Icc 0 D :=
    ⟨le_max_left _ _, max_le hd ((sub_le_self _ hb).trans up)⟩
  apply ((iso _ _ hzy hu).2 i).trans
  rw [abs_le]
  constructor
  · linarith only [low, show sSup (A y)-B ≤ z y from le_max_right _ _]
  · exact sub_le_iff_le_add.mpr (max_le (add_nonneg hb hu.1) (by linarith only [lim]))

/-- The tagged pair reads the two zero-modulus thermal densities. -/
def tagged (z : X) (f : State) :=
  ∑ l : Bool, (f.field false (.inr (0,l))).thermal 0 z

def gainAt (W : ℝ) (z : X) := heating m (z 2) * z 0 / W

theorem survey_on_flows {S : Type*} {D : ℝ} (hd : 0 < D)
    (base : Flow Bool Vec (Unit ⊕ Bool)) (h : Admissible base φ)
    (w : 0 < base.geo.window (weight m φ)) (r : Readouts) (B : ℝ)
    (ε : S → ℝ) (he : ∀ j, 0 ≤ ε j) (loc : S → X) (ht : ∀ j, 0 ≤ loc j 0) :
    let W := base.geo.window (weight m φ)
    let f := fun u => allocation m U base φ (3*D) (D+u)
    Recover D B ε (fun j u => tagged (loc j) (f u)) (fun u => (f u).eight φ r) ↔
      ∀ d ∈ Set.Icc 0 D, (∀ j, gainAt m W (loc j)*d ≤ 2*ε j) → d ≤ 2*B := by
  let W := base.geo.window (weight m φ)
  let f := fun u => allocation m U base φ (3*D) (D+u)
  have valid (u : ℝ) (hu : u ∈ Set.Icc 0 D) : D+u ∈ Set.Icc 0 (3*D) :=
    ⟨add_nonneg hd.le hu.1, by linarith only [hu.2,hd]⟩
  have read (u : ℝ) (hu : u ∈ Set.Icc 0 D) (z : X) :
      tagged z (f u) = 2 + gainAt m W z * (D+u) := by
    have b : 0 ≤ (D+u)/(2*W) := div_nonneg (valid u hu).1 (mul_pos zero_lt_two w).le
    simp +decide [tagged, f, allocation, joined, Flow.join, flow, mix, Hidden.slope, field,
      Bulk.Field.thermal, Bulk.Field.mass, Shear.field, Fintype.sum_bool, gainAt, W,
      Real.sq_sqrt b]
    field_simp
    ring
  apply survey hd.le B ε (fun j => gainAt m W (loc j)) he
  · intro j u v hu hv
    have gp : 0 ≤ gainAt m W (loc j) := by
      exact div_nonneg (mul_nonneg (add_nonneg (m.positive _).le (mul_nonneg
        (mul_nonneg zero_le_two (m.active _).le) (sq_nonneg _))) (ht _)) w.le
    change |tagged _ (f u) - tagged _ (f v)| = _
    rw [read u hu, read v hv, add_sub_add_left_eq_sub, ← mul_sub,
      add_sub_add_left_eq_sub, abs_mul, abs_of_nonneg gp]
  intro u v hu hv
  obtain ⟨_,_,a,b,k⟩ := interval m U h r w _ (valid u hu)
  obtain ⟨_,_,c,d,_⟩ := interval m U h r w _ (valid v hv)
  have eq₂ : |(f u).eight φ r 2 - (f v).eight φ r 2| = |u-v| := by
    unfold f
    rw [a,c,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  refine ⟨eq₂,fun i => ?_⟩
  by_cases hi : i = 2
  · subst i
    exact eq₂.le
  by_cases hj : i = 3
  · subst i
    rw [b,d,sub_sub_sub_cancel_left,add_sub_add_left_eq_sub,abs_sub_comm]
  rw [(k _ (valid v hv)).2.2.2 i hi hj, sub_self, abs_zero]
  exact abs_nonneg _

end Kasumi.General.Layered
#print axioms Kasumi.General.Layered.positive
#print axioms Kasumi.General.Layered.viscous
#print axioms Kasumi.General.Layered.impulse_change
#print axioms Kasumi.General.Layered.thermal_change
#print axioms Kasumi.General.Layered.impulse_c1
#print axioms Kasumi.General.Layered.heating_c1
#print axioms Kasumi.General.Layered.thermal_c1
#print axioms Kasumi.General.Layered.total_change
#print axioms Kasumi.General.Layered.total_c1
#print axioms Kasumi.General.Layered.impulse
#print axioms Kasumi.General.Layered.rate
#print axioms Kasumi.General.Layered.laws
#print axioms Kasumi.General.Layered.reaction
#print axioms Kasumi.General.Layered.drag_work
#print axioms Kasumi.General.Layered.mean
#print axioms Kasumi.General.Layered.net
#print axioms Kasumi.General.Layered.exchange_heat
#print axioms Kasumi.General.Layered.gas_solid_exchange
#print axioms Kasumi.General.Layered.liquid_solid_exchange
#print axioms Kasumi.General.Layered.shift
#print axioms Kasumi.General.Layered.mass_weight
#print axioms Kasumi.General.Layered.same
#print axioms Kasumi.General.Layered.at_point
#print axioms Kasumi.General.Layered.inside
#print axioms Kasumi.General.Layered.densities
#print axioms Kasumi.General.Layered.sheets
#print axioms Kasumi.General.Layered.regular
#print axioms Kasumi.General.Layered.finite
#print axioms Kasumi.General.Layered.thermodynamics
#print axioms Kasumi.General.Layered.admissible
#print axioms Kasumi.General.Layered.weak
#print axioms Kasumi.General.Layered.weight_test
#print axioms Kasumi.General.Layered.tested_add
#print axioms Kasumi.General.Layered.shift_heat
#print axioms Kasumi.General.Layered.drag_lower
#print axioms Kasumi.General.Layered.surface
#print axioms Kasumi.General.Layered.equal
#print axioms Kasumi.General.Layered.indistinguishable
#print axioms Kasumi.General.Layered.interval
#print axioms Kasumi.General.Layered.off_axis
#print axioms Kasumi.General.Layered.active_window
#print axioms Kasumi.General.Layered.pair_integral
#print axioms Kasumi.General.Layered.continuum
#print axioms Kasumi.General.Layered.survey
#print axioms Kasumi.General.Layered.survey_on_flows
