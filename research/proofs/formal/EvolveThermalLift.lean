import EvolveThermalField
import GeneralObstruction

/-! One cell and no internal interfaces. The distributional balance follows
for every test supported in the closed cylinder, while the pointwise laws
also hold at both times and at every point of the spatial boundary. -/
noncomputable section
namespace Kasumi.General.Thermal
open Coupled MeasureTheory Filter Finset

def geometry : Geometry Unit Empty where
  zone := box
  cell _ := box
  surface := 0
  point := Empty.elim
  minus := Empty.elim
  plus := Empty.elim
  normal := Empty.elim
  speed := Empty.elim

theorem test_derivative {f : Scalar} (h : Test box f) (k : Slot) :
    (∫ x in box, dx k f x) = 0 := by
  have z : ∀ x ∉ box, dx k f x = 0 := by
    intro x hx
    have hn : x ∉ tsupport f := fun ht => hx (h.interior ht)
    simp [dx, fderiv_of_not_mem_tsupport ℝ hn]
  have hi := h.smooth.continuous.integrable_of_hasCompactSupport (μ := volume) h.compact
  have hd := (dx_cont h.smooth k).integrable_of_hasCompactSupport
    (μ := volume) (h.compact.fderiv_apply ℝ (basis k))
  have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : X => (1:ℝ)) (g := f) (μ := volume) (v := basis k)
    (by simp) (by simpa [dx] using hd) (by simpa using hi)
    (differentiable_const 1) (h.smooth.differentiable le_rfl)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z]
  simpa [dx] using hb

theorem variation : Variation geometry where
  finite _ _ _ := by simp [geometry]
  gauss k f h := by simpa [geometry] using test_derivative (h ()) k

def lift (w : Scalar) : Flow Unit Empty Axis where
  geo := geometry
  field _ := liftField w
  phase _ := ![.gas, .liquid, .solid]
  transfer _ _ _ _ := 0
  input _ x := exchange x ((liftField w 0).e x)
  entropy _ _ _ := 0
  mode := Empty.elim

theorem constant_divergence (J : Current) (x : X) (h : ∀ k y, J k y = J k x) :
    divergence J x = 0 := by
  refine sum_eq_zero fun k _ => ?_
  rw [show J k = fun _ => J k x from funext (h k)]
  simp [dx]

variable (w : Scalar)

theorem lift_current_regular (hw : ContDiff ℝ 1 w) : RegularCurrents (lift w) where
  mass i _ k := contDiff_const (c := (liftField w i).mass k 0)
  momentum i j _ k := contDiff_const (c := (liftField w i).momentum j k 0)
  energy i _ k := by
    change ContDiff ℝ 1 ((liftField w i).total k)
    rw [lift_total_eq]
    exact lift_thermal_c1 i w hw k
  thermal i _ k := lift_thermal_c1 i w hw k
  piola i j _ k := contDiff_const (c := (liftField w i).column j k 0)
  evolution i j a _ k := contDiff_const (c := (liftField w i).evolution j a k 0)

theorem lift_laws (hw : ContDiff ℝ 1 w) (c : Unit) {x : X}
    (hd : dx 0 w x = 2 * Real.sqrt (beta x * w x)) (i : Axis) :
    ((lift w).atPoint c x i).Laws where
  regular := lift_regular i w hw x
  density := one_pos
  mass := constant_divergence _ _ (fun _ _ => rfl)
  momentum j := by
    have he : ((lift w).atPoint c x i).force j = 0 := by
      simp [Flow.atPoint, lift, actionAt]
    rw [he]
    exact constant_divergence _ _ (fun _ _ => rfl)
  energy := by
    change divergence (liftField w i).total x = exchange x ((liftField w 0).e x) i
    rw [lift_total_eq, lift_thermal_rate i w hw, hd]
    simp [exchange, liftField, base, direction]
  piola _ := constant_divergence _ _ (fun _ _ => rfl)
  evolution _ _ := constant_divergence _ _ (fun _ _ => rfl)

theorem lift_viscous (c : Unit) (x : X) (i : Axis) :
    ((lift w).atPoint c x i).viscous = 0 := by
  simp [Flow.atPoint, lift, Bulk.Point.viscous, Bulk.Field.viscous, liftField, contract]

theorem lift_interior (hw : ContDiff ℝ 1 w) (c : Unit) {x : X}
    (hd : dx 0 w x = 2 * Real.sqrt (beta x * w x)) : Interior (lift w) c x where
  laws := lift_laws w hw c hd
  viscosity i := (lift_viscous w c x i).ge
  reaction := by simp [lift, Paired]
  dissipate := by simp [lift, workAt]
  energy := exchange_conservative _ _

theorem lift_solution (hw : ContDiff ℝ 1 w)
    (hd : ∀ x ∈ box, dx 0 w x = 2 * Real.sqrt (beta x * w x)) : Solution (lift w) where
  geometry := variation
  cover := by
    filter_upwards [ae_restrict_mem box_closed.measurableSet] with x hx
    exact ⟨(), hx, fun _ _ => rfl⟩
  regular := lift_current_regular w hw
  interior c := by
    filter_upwards [ae_restrict_mem box_closed.measurableSet] with x hx
    exact lift_interior w hw c (hd x hx)
  transmission := Eventually.of_forall fun s => Empty.elim s

theorem lift_compatible : Compatible (lift w) where
  columns _ _ := Eventually.of_forall fun s => Empty.elim s
  matrix _ _ _ := Eventually.of_forall fun s => Empty.elim s

theorem lift_compression (c : Unit) (x : X) : (lift w).compression c x = 0 := by
  simp [Flow.compression, Flow.atPoint, lift, Bulk.Point.compression, Bulk.Field.compression,
    liftField, Bulk.Field.grad, trace, dx]

theorem lift_finite (φ : Scalar) : FiniteHeat (lift w) φ where
  compression _ := by simp [lift_compression]
  drag _ := by simp [Flow.drag, dragAt, workAt, lift]
  visc _ _ := by simp [Flow.visc, loss, lift_viscous]
  press := by simp [Geometry.areaOK, lift, geometry]
  shock := by simp [Geometry.areaOK, lift, geometry]
  slip := by simp [Geometry.areaOK, lift, geometry]


/-- Prescribed mechanical fields, phase assignment, constitutive law and
full initial and lateral data. The realized power is computed from the gas
energy of the candidate, so it need not agree between different histories. -/
structure Medium (p : Flow Unit Empty Axis) : Prop where
  solved : Solution p
  domain : p.geo = geometry
  phases : p.phase () = ![.gas, .liquid, .solid]
  transfer : p.transfer = 0
  entropy : p.entropy = 0
  mechanical : ∀ i, (p.field () i).ρ = (fun _ => 1) ∧ (p.field () i).v = 0 ∧
    (p.field () i).pressure = (fun _ => 1) ∧ (p.field () i).q = 0 ∧
    (p.field () i).F = (fun _ => eye) ∧ (p.field () i).W = 0 ∧ (p.field () i).τ = 0
  closure : ∀ x ∈ box, p.input () x = exchange x ((p.field () 0).e x)

structure Problem (p : Flow Unit Empty Axis) : Prop extends Medium p where
  data : ∀ x ∈ box, x 0 = 0 ∨ lateral x → ∀ i, (p.field () i).e x = base i

theorem lift_medium (hw : ContDiff ℝ 1 w)
    (hd : ∀ x ∈ box, dx 0 w x = 2 * Real.sqrt (beta x * w x)) :
    Medium (lift w) where
  solved := lift_solution w hw hd
  domain := rfl
  phases := rfl
  transfer := rfl
  entropy := rfl
  mechanical _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  closure _ _ := rfl

theorem lift_problem (hw : ContDiff ℝ 1 w)
    (hd : ∀ x ∈ box, dx 0 w x = 2 * Real.sqrt (beta x * w x))
    (hz : ∀ x ∈ box, x 0 = 0 ∨ lateral x → w x = 0) : Problem (lift w) where
  toMedium := lift_medium w hw hd
  data x hx hz' i := by simp [lift, liftField, hz x hx hz']

/-- Record all attained primitive values, the stored-energy law, all
interaction powers and forces, and the phase and entropy labels. -/
def values (p : Flow Unit Empty Axis) (x : X) (i : Axis) :=
  let r := p.field () i
  (r.ρ x, r.v x, r.e x, r.pressure x, r.q x, r.F x, r.W, r.τ x,
    p.phase () i, p.entropy () i x, p.transfer () x i, p.input () x i)

theorem same_data {p q : Flow Unit Empty Axis} (hp : Problem p) (hq : Problem q)
    {x : X} (hx : x ∈ box) (h : x 0 = 0 ∨ lateral x) (i : Axis) :
    values p x i = values q x i := by
  obtain ⟨pρ,pv,pp,pq,pF,pW,pτ⟩ := hp.mechanical i
  obtain ⟨qρ,qv,qp,qq,qF,qW,qτ⟩ := hq.mechanical i
  simp only [values, pρ, pv, pp, pq, pF, pW, pτ, qρ, qv, qp, qq, qF, qW, qτ,
    hp.phases, hq.phases, hp.entropy, hq.entropy, hp.transfer, hq.transfer,
    hp.closure x hx, hq.closure x hx, hp.data x hx h, hq.data x hx h]

theorem lift_system (hw : ContDiff ℝ 1 w)
    (hd : ∀ x ∈ box, dx 0 w x = 2 * Real.sqrt (beta x * w x))
    {φ : Scalar} (h : Test box φ) : WeakSystem (lift w) φ :=
  weak_system (lift_solution w hw hd) (lift_compatible w) h (lift_finite w φ)

end Kasumi.General.Thermal
#print axioms Kasumi.General.Thermal.test_derivative
#print axioms Kasumi.General.Thermal.variation
#print axioms Kasumi.General.Thermal.constant_divergence
#print axioms Kasumi.General.Thermal.lift_current_regular
#print axioms Kasumi.General.Thermal.lift_laws
#print axioms Kasumi.General.Thermal.lift_viscous
#print axioms Kasumi.General.Thermal.lift_interior
#print axioms Kasumi.General.Thermal.lift_solution
#print axioms Kasumi.General.Thermal.lift_compatible
#print axioms Kasumi.General.Thermal.lift_compression
#print axioms Kasumi.General.Thermal.lift_finite
#print axioms Kasumi.General.Thermal.lift_medium
#print axioms Kasumi.General.Thermal.lift_problem
#print axioms Kasumi.General.Thermal.same_data
#print axioms Kasumi.General.Thermal.lift_system
