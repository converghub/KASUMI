import EvolveNumerical
import EvolveSolid

/-! Three-dimensional shearing transport of an energy partition.
The solid stiffness is one, each fluid stiffness is zero. -/
noncomputable section
namespace Kasumi.Evolve.Moving
open Set Coupled General General.Thermal MeasureTheory Finset
open scoped Topology

variable (a U : ℝ)

def push (y : X) : X := ![y 0, y 1 + (U + a*y 2)*y 0, y 2, y 3]
def back (x : X) : X := ![x 0, x 1 - (U + a*x 2)*x 0, x 2, x 3]

theorem back_push (y : X) : back a U (push a U y) = y := by
  funext j
  fin_cases j <;> simp [push,back]

theorem push_back (x : X) : push a U (back a U x) = x := by
  funext j
  fin_cases j <;> simp [push,back]

theorem smooth_back : ContDiff ℝ 1 (back a U) := by
  apply contDiff_pi.mpr
  intro j
  have d (j : Slot) : ContDiff ℝ 1 (fun x : X => x j) := contDiff_apply ℝ ℝ j
  fin_cases j
  · exact d 0
  · exact (d 1).sub ((contDiff_const.add (contDiff_const.mul (d 2))).mul (d 0))
  · exact d 2
  · exact d 3

theorem smooth_push : ContDiff ℝ 1 (push a U) := by
  apply contDiff_pi.mpr
  intro j
  have d (j : Slot) : ContDiff ℝ 1 (fun x : X => x j) := contDiff_apply ℝ ℝ j
  fin_cases j
  · exact d 0
  · exact (d 1).add ((contDiff_const.add (contDiff_const.mul (d 2))).mul (d 0))
  · exact d 2
  · exact d 3

def motion : X ≃ₜ X := ⟨⟨push a U, back a U, back_push a U, push_back a U⟩,
  (smooth_push a U).continuous, (smooth_back a U).continuous⟩

def zone := back a U ⁻¹' box

theorem swept : zone a U = motion a U '' box := by
  ext x
  exact ⟨fun h => ⟨_,h,push_back a U x⟩, by
    rintro ⟨y,hy,rfl⟩
    exact show back a U (push a U y) ∈ box by rwa [back_push]⟩

theorem zone_closed : IsClosed (zone a U) :=
  box_closed.preimage (smooth_back a U).continuous

theorem zone_dense : zone a U ⊆ closure (_root_.interior (zone a U)) := by
  rw [swept,← Homeomorph.image_interior,← Homeomorph.image_closure]
  exact Set.image_mono box_dense

def distortion (t : ℝ) (A : Vec) : Vec := ![A 0 + (U + a*A 1)*t,A 1,A 2]

theorem material_gradient (t : ℝ) (A : Vec) :
    Solid.gradient (distortion a U) t A = shearMap (a*t) := by
  funext i j
  let P (i : Axis) : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have de : (fun z => distortion a U t z i) = fun z =>
      if i = 0 then z 0 + (U+a*z 1)*t else z i := by
    funext z
    fin_cases i <;> simp [distortion]
  have smooth : DifferentiableAt ℝ (distortion a U t) A := by
    apply differentiableAt_pi.mpr
    intro j
    fin_cases j <;> simp [distortion] <;> fun_prop
  have d := (P i).hasFDerivAt.comp A smooth.hasFDerivAt
  change HasFDerivAt (fun z => distortion a U t z i) _ A at d
  rw [de] at d
  change (P i).comp (fderiv ℝ (distortion a U t) A) (Pi.single j 1) = _
  rw [← d.fderiv]
  by_cases hi : i = 0
  · simp only [hi,if_true]
    have h := (P 0).hasFDerivAt (x := A)
    have l := (P 1).hasFDerivAt (x := A)
    change fderiv ℝ (fun x => P 0 x + (U + a * P 1 x) * t) A (Pi.single j 1) = _
    rw [(h.add (((l.const_mul a).const_add U).mul_const t)).fderiv]
    fin_cases j <;> simp [P,shearMap,shearGrad,eye,Pi.single_apply]
    ring
  · simp only [hi,if_false]
    rw [show (fun z : Vec => z i) = P i from rfl,(P i).hasFDerivAt.fderiv]
    fin_cases i <;> fin_cases j <;> simp_all [P,shearMap,shearGrad,eye,Pi.single_apply]

theorem motion_rate (t : ℝ) (A : Vec) :
    HasDerivAt (fun s => distortion a U s A) ![U + a*A 1,0,0] t := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · simpa [distortion] using
      (((hasDerivAt_id' t).const_mul (U+a*A 1)).const_add (A 0))
  · exact hasDerivAt_const t (A 1)
  · exact hasDerivAt_const t (A 2)

def stiffness (i : Axis) : ℝ := if i=2 then 1 else 0
def carried (w : Scalar) (i : Axis) (x : X) :=
  base i + direction i * w (back a U x) + a^2 * x 0

def material (w : Scalar) (i : Axis) : Bulk.Field :=
  { General.Shear.field (stiffness i) a U with e := carried a U w i }

variable {w : Scalar} (i : Axis)

theorem carried_c1 (hw : ContDiff ℝ 1 w) : ContDiff ℝ 1 (carried a U w i) :=
  (contDiff_const.add (contDiff_const.mul (hw.comp (smooth_back a U)))).add
    (contDiff_const.mul (contDiff_apply ℝ ℝ (0:Slot)))

theorem along_material (hw : ContDiff ℝ 1 w) (x : X) :
    dx 0 (carried a U w i) x + (U + a*x 2)*dx 1 (carried a U w i) x =
      direction i * dx 0 w (back a U x) + a^2 := by
  let V := basis 0 + (U + a*x 2) • basis 1
  have path (s : ℝ) : back a U (x + s • V) = ray 0 (back a U x) s := by
    funext j
    fin_cases j <;> simp +decide [V,basis,back,ray,Pi.single_apply]
    ring
  have d := along (hw.differentiable le_rfl (back a U x)) 0
  have d' := ((d.const_mul (direction i)).const_add (base i)).add
    (((hasDerivAt_id' (0:ℝ)).const_add (x 0)).const_mul (a^2))
  have ht : HasDerivAt (fun s : ℝ => carried a U w i (x + s • V))
      (direction i * dx 0 w (back a U x) + a^2) 0 := by
    have e (s : ℝ) : (x + s • V) 0 = x 0 + s := by simp [V,basis,Pi.single_apply]
    simp only [carried,path,e]
    simpa only [mul_one] using d'
  have df := (carried_c1 a U i hw).differentiable le_rfl x
  have h := HasDerivAt.unique (df.hasFDerivAt.hasLineDerivAt V) ht
  simpa only [V,dx,map_add,map_smul,smul_eq_mul] using h

theorem thermal_c1 (hw : ContDiff ℝ 1 w) (k : Slot) :
    ContDiff ℝ 1 ((material a U w i).thermal k) := by
  refine ((General.Shear.mass_c1 (stiffness i) a U k).mul (carried_c1 a U i hw)).add ?_
  cases k using Fin.cases <;> exact contDiff_const

theorem total_c1 (hw : ContDiff ℝ 1 w) (k : Slot) :
    ContDiff ℝ 1 ((material a U w i).total k) := by
  let ref := General.Shear.field (stiffness i) a U
  have eq : (material a U w i).total k = fun x =>
      ref.total k x - ref.thermal k x + (material a U w i).thermal k x := by
    funext z
    change (material a U w i).thermal k z + ref.mass k z *
        (ref.W (ref.F z) - ref.kinetic z) + (∑ l, ref.momentum l k z * ref.v z l) = _
    unfold Bulk.Field.total
    ring
  rw [eq]
  exact ((General.Shear.total_c1 (stiffness i) a U k).sub
    (General.Shear.thermal_c1 (stiffness i) a U k)).add (thermal_c1 a U i hw k)

theorem thermal_rate (hw : ContDiff ℝ 1 w) (x : X) :
    divergence (material a U w i).thermal x =
      direction i * dx 0 w (back a U x) + a^2 := by
  have h0 : (material a U w i).thermal 0 = carried a U w i := by
    funext z
    simp [Bulk.Field.thermal,Bulk.Field.mass,material,General.Shear.field]
  have h1 : dx 1 ((material a U w i).thermal 1) x =
      (U + a*x 2) * dx 1 (carried a U w i) x := by
    apply (along ((thermal_c1 a U i hw 1).differentiable le_rfl x) 1).unique
    have ex (s : ℝ) : (material a U w i).thermal 1 (ray 1 x s) =
        (U + a*x 2) * carried a U w i (ray 1 x s) := by
      change 1 * (U + a * ray 1 x s 2) * _ + (0:ℝ) = _
      simp +decide [ray,basis,Pi.single_apply,material]
    simp only [ex]
    exact (along ((carried_c1 a U i hw).differentiable le_rfl x) 1).const_mul _
  have hz : (material a U w i).thermal 2 = 0 ∧ (material a U w i).thermal 3 = 0 := by
    constructor <;> funext z
    · change 1 * (0:ℝ) * _ + 0 = 0
      ring
    · change 1 * (0:ℝ) * _ + 0 = 0
      ring
  rw [divergence,Fin.sum_univ_four,h0,h1,hz.1,hz.2,along_material a U i hw]
  simp [dx]

def region : Geometry Unit Empty := {geometry with zone := zone a U, cell := fun _ => zone a U}

def physical (w : Scalar) : State where
  geo := region a U
  field _ := material a U w
  phase _ := ![.gas, .liquid, .solid]
  transfer _ _ _ _ := 0
  input _ x := exchange (back a U x) ((material a U w 0).e x - a^2*x 0)
  entropy _ _ _ := 0
  mode := Empty.elim

theorem point_eq (w : Scalar) (c : Unit) (x : X) :
    (physical a U w).atPoint c x i =
      ⟨material a U w i, x, 0, direction i * (2 * Real.sqrt (beta (back a U x) *
        w (back a U x)))⟩ := by
  simp [Flow.atPoint,physical,actionAt,exchange,material,carried,base,direction]
  funext j
  simp [actionAt]

def Equations (w : Scalar) :=
  ∀ y ∈ box, dx 0 w y = 2 * Real.sqrt (beta y * w y)

theorem laws (hw : ContDiff ℝ 1 w) (hd : Equations w)
    (c : Unit) {x : X} (hx : x ∈ zone a U) :
    ((physical a U w).atPoint c x i).Laws := by
  rw [point_eq]
  have reg : (material a U w i).Regular x :=
    { General.Shear.regular (stiffness i) a U x with
      u := fun k => (thermal_c1 a U i hw k).differentiable le_rfl x }
  refine Bulk.Point.laws_of_heat reg one_pos (General.Shear.continuity (stiffness i) a U x)
    (General.Shear.impulse (stiffness i) a U x) (General.Shear.piola (stiffness i) a U x)
    (General.Shear.kinematics (stiffness i) a U x) ?_
  change divergence (material a U w i).thermal x =
    (General.Shear.point (stiffness i) a U x).compression +
    (General.Shear.point (stiffness i) a U x).viscous + _ - Bulk.dot _ 0
  rw [thermal_rate a U i hw,hd _ hx,General.Shear.compression,General.Shear.viscous]
  simp [Bulk.dot,add_comm]

theorem zero_integral {D : Set X} {f : Scalar} (h : Test D f) (k : Slot) :
    (∫ x in D, dx k f x) = 0 := by
  have z : ∀ x ∉ D, dx k f x = 0 := by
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

theorem variation : Variation (region a U) where
  finite _ _ _ := by simp [region,geometry]
  gauss k f h := by simpa [region,geometry] using zero_integral (h ()) k

theorem all_regular (hw : ContDiff ℝ 1 w) : RegularCurrents (physical a U w) where
  mass j _ := General.Shear.mass_c1 (stiffness j) a U
  momentum j k _ := General.Shear.momentum_c1 (stiffness j) a U k
  energy j _ := total_c1 a U j hw
  thermal j _ := thermal_c1 a U j hw
  piola j k _ := General.Shear.column_c1 (stiffness j) a U k
  evolution j k l _ := General.Shear.evolution_c1 (stiffness j) a U k l

theorem exact_flow (hw : ContDiff ℝ 1 w) (hd : Equations w) :
    Solution (physical a U w) where
  geometry := variation a U
  cover := by
    filter_upwards [ae_restrict_mem (zone_closed a U).measurableSet] with x hx
    exact ⟨(),hx,fun _ _ => rfl⟩
  regular := all_regular a U hw
  interior c := by
    filter_upwards [ae_restrict_mem (zone_closed a U).measurableSet] with x hx
    refine ⟨fun j => laws a U j hw hd c hx, ?_, ?_, ?_, exchange_conservative _ _⟩
    · intro j
      exact (General.Shear.viscous (stiffness j) a U x).symm ▸ sq_nonneg _
    · simp [physical,Paired]
    · simp [physical,workAt]
  transmission := Filter.Eventually.of_forall fun s => Empty.elim s

/-- Recover the material equation from the conserved currents, including
at the initial time and on the moving wall. -/
theorem reverse_equation (hw : ContDiff ℝ 1 w) (hs : Solution (physical a U w)) :
    Equations w := by
  have ae : ∀ᵐ x ∂volume.restrict (zone a U), Interior (physical a U w) () x :=
    hs.interior ()
  let f := fun y => 2 * Real.sqrt (beta y * w y)
  have hc : Continuous f := continuous_const.mul (beta_c1.continuous.mul hw.continuous).sqrt
  have h : EqOn (dx 0 w ∘ back a U) (f ∘ back a U) (zone a U) := by
    refine Measure.eqOn_of_ae_eq (μ := volume) ?_
      ((dx_cont hw 0).comp (smooth_back a U).continuous).continuousOn
      (hc.comp (smooth_back a U).continuous).continuousOn (zone_dense a U)
    filter_upwards [ae] with x hx
    have h0 := hx.laws 0
    rw [point_eq] at h0
    have ht := Bulk.Point.heat h0
    change divergence (material a U w 0).thermal x =
      (General.Shear.point (stiffness 0) a U x).compression +
      (General.Shear.point (stiffness 0) a U x).viscous + _ - Bulk.dot _ 0 at ht
    rw [thermal_rate a U 0 hw,General.Shear.compression,General.Shear.viscous] at ht
    simp [Bulk.dot,direction] at ht
    unfold f
    simp only [Function.comp_apply]
    linarith only [ht]
  intro y hy
  have hp : push a U y ∈ zone a U := by
    change back a U (push a U y) ∈ box
    rwa [back_push]
  simpa only [Function.comp_apply,back_push,f] using h hp

theorem smooth_of_solution (hs : Solution (physical a U w)) : ContDiff ℝ 1 w := by
  have hc : ContDiff ℝ 1 ((material a U w 0).thermal 0) := hs.regular.thermal 0 () 0
  have eq : w = fun y => (material a U w 0).thermal 0 (push a U y) - a^2*y 0 - 1 := by
    funext y
    simp only [Bulk.Field.thermal,Bulk.Field.mass,material,carried,back_push]
    simp [General.Shear.field,push,base,direction]
  exact eq.symm ▸ (((hc.comp (smooth_push a U)).sub
    (contDiff_const.mul (contDiff_apply ℝ ℝ (0:Slot)))).sub contDiff_const)

theorem exact_iff : Solution (physical a U w) ↔ ContDiff ℝ 1 w ∧ Equations w := by
  constructor
  · intro h
    have hw := smooth_of_solution a U h
    exact ⟨hw,reverse_equation a U hw h⟩
  · rintro ⟨hw,hd⟩
    exact exact_flow a U hw hd

/-- The prescribed data are Eulerian gas energy on the initial slice
and the moving lateral wall. The other traces follow from the ansatz. -/
structure Data (u w : Scalar) : Prop where
  solved : Solution (physical a U w)
  gasTrace : ∀ x ∈ zone a U, x 0 = 0 ∨ lateral (back a U x) →
    gas (physical a U w) x = 1 + beta (back a U x)*(u (back a U x))^2 + a^2*x 0

variable {u : Scalar}

theorem transported_value (w : Scalar) (x : X) :
    gas (physical a U w) x = 1 + w (back a U x) + a^2*x 0 := by
  simp [gas,physical,material,carried,base,direction]

theorem on_shape {y : X} (hy : y ∈ box) : push a U y ∈ zone a U := by
  change back a U (push a U y) ∈ box
  rwa [back_push]

theorem data_iff : Data a U u w ↔ Seeded u (lift w) := by
  constructor
  · intro hp
    obtain ⟨hw,hd⟩ := (exact_iff a U).mp hp.solved
    refine ⟨lift_medium w hw hd, ?_⟩
    intro y hy hz j
    have ht := hp.gasTrace _ (on_shape a U hy) (by rw [back_push]; exact hz)
    rw [transported_value,back_push] at ht
    have e : w y = beta y*(u y)^2 := by linarith only [ht]
    simp [lift,liftField,e]
  · intro hp
    have e : increment (lift w) = w := by
      funext y
      simp [increment,lift,liftField,base,direction]
    have hc := increment_c1 _ hp.toMedium
    have hd := increment_equation _ hp.toMedium
    rw [e] at hc hd
    refine ⟨exact_flow a U hc hd, ?_⟩
    intro x hx hz
    have hi := hp.data (back a U x) hx hz 0
    rw [transported_value]
    simpa [lift,liftField,direction,base] using hi

theorem to_data {p : State} (hp : Seeded u p) : Data a U u (increment p) := by
  refine (data_iff a U).mpr ⟨lift_medium _ (increment_c1 _ hp.toMedium)
    (increment_equation _ hp.toMedium), ?_⟩
  intro y hy hz j
  exact (seeded_form hp hy j).symm.trans (hp.data y hy hz j)

theorem same_at {v : Scalar} (x : X) (h : w (back a U x) = v (back a U x)) (j : Axis) :
    values (physical a U w) x j = values (physical a U v) x j := by
  simp only [values,physical,material,carried,h]

theorem same_traces {v : Scalar} (hw : Data a U u w) (hv : Data a U u v)
    (x : X) (hx : x ∈ zone a U) (hd : x 0 = 0 ∨ lateral (back a U x)) (j : Axis) :
    values (physical a U w) x j = values (physical a U v) x j := by
  have e := (hw.gasTrace x hx hd).trans (hv.gasTrace x hx hd).symm
  rw [transported_value,transported_value] at e
  exact same_at a U x (by linarith only [e]) j

/-- The nonnegative seed determines all attained values if and only
if its positive set together with the zero-exchange wall is dense. -/
theorem moving_ibvp (h : Schedule u) :
    (∃ w, Data a U u w) ∧
    ((∀ w v, Data a U u w → Data a U u v → ∀ x ∈ zone a U, ∀ j,
      values (physical a U w) x j = values (physical a U v) x j) ↔ seedDense u) := by
  refine ⟨⟨_,to_data a U (started h)⟩, ?_, ?_⟩
  · intro hu
    by_contra hn
    obtain ⟨p,q,hp,hq,hne⟩ := missing_seed h hn
    apply hne
    intro y hy
    have eq := congrArg (fun tup => tup.2.2.1)
      (hu _ _ (to_data a U hp) (to_data a U hq) _ (on_shape a U hy) 0)
    change gas (physical a U (increment p)) _ = gas (physical a U (increment q)) _ at eq
    rw [transported_value,transported_value,back_push] at eq
    exact same_fields hp hq hy (by linarith only [eq])
  · intro hc v f hv hf x hx
    have eq := congrArg (fun tup => tup.2.2.1)
      (unique_seed h hc ((data_iff a U).mp hv) ((data_iff a U).mp hf) _ hx 0)
    apply same_at
    simpa [values,lift,liftField,base,direction] using eq

theorem moving_gap :
    let u : Scalar := fun _ => 0
    let y := push a U (Thermal.center 1)
    Data a U u (shift false) ∧ Data a U u (shift true) ∧ y ∈ zone a U ∧
      gas (physical a U (shift true)) y - gas (physical a U (shift false)) y = 1 := by
  intro u y
  have h (b : Bool) : Data a U u (shift b) := by
    refine (data_iff a U).mpr ⟨(problem b).toMedium, ?_⟩
    intro x hx he j
    simpa [u] using (problem b).data x hx he j
  refine ⟨h false,h true,on_shape a U (center_mem zero_le_one le_rfl),?_⟩
  unfold y
  rw [transported_value,transported_value,back_push]
  simp [shift,amplitude,beta_center,show Thermal.center 1 0 = 1 by simp [Thermal.center]]

theorem rotation (w : Scalar) (x : X) :
    let p := physical a U w
    let m := p.field () i
    m.grad x 1 0 - m.grad x 0 1 = -a ∧ jac (m.F x) = 1 ∧
      (p.atPoint () x i).viscous = a^2 :=
  ⟨General.Shear.curl (stiffness i) a U x, General.Shear.orientation (stiffness i) a U x,
    General.Shear.viscous (stiffness i) a U x⟩

theorem moving_sharp {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let z := trial halfSeed b c
    let v := deposit (-halfSeed)
    let x := push a U (Thermal.center 1)
    Data a U halfSeed v ∧ Approximate halfSeed z |b| |c| ∧ x ∈ zone a U ∧
      |(reconstructed z 0 (back a U x) + a^2*x 0) - gas (physical a U v) x| =
        (|b|+|c|) * (3+(|b|+|c|)) := by
  intro z v x
  have hs : Schedule halfSeed := constant_schedule (by norm_num : (0:ℝ) ≤ 1/2)
  refine ⟨(data_iff a U).mpr (started hs), trial_residual hs b c,
    on_shape a U (center_mem zero_le_one le_rfl), ?_⟩
  unfold x
  rw [transported_value,back_push,add_sub_add_right_eq_sub]
  simpa only [firstBranch,lift,liftField,base,direction,one_mul,z,v,
    Matrix.cons_val_zero] using trial_sharp hb hc

/-- Apply the very same constitutive law also to the approximate
field. The absolute value in its input is needed for signed amplitudes. -/
def squareField (z : Scalar) (y : X) := beta y * (z y)^2

theorem actual_input (z : Scalar) {x : X} (hx : x ∈ zone a U) :
    (physical a U (squareField z)).input () x i =
      direction i * (2 * beta (back a U x) * |z (back a U x)|) := by
  have hb := (beta_bounds (show back a U x ∈ box from hx)).1
  simp only [physical,material,carried,add_sub_cancel_right,exchange,base,direction,
    Matrix.cons_val_zero,one_mul,add_sub_cancel_left,squareField,← mul_assoc,← sq,
    ← mul_pow,Real.sqrt_sq_eq_abs,abs_mul,abs_of_nonneg hb]

def fixedPart (p : State) (x : X) (j : Axis) :=
  let m := p.field () j
  (m.ρ x,m.v x,m.pressure x,m.q x,m.F x,m.W,m.τ x,p.phase () j,p.entropy () j x,
    p.transfer () x j)

def accuracy (p q : State) (j : Axis) (x : X) (D : ℝ) :=
  fixedPart p x j = fixedPart q x j ∧
  |(p.field () j).e x - (q.field () j).e x| ≤ D*(3+D) ∧
  |p.input () x j - q.input () x j| ≤ 2*D

theorem moving_state (h : Schedule u) (hs : ∀ x ∈ box, u x ≤ 1/2)
    (hc : seedDense u) (hp : Data a U u w) {z : Scalar} {D : ℝ}
    {x : X} (hx : x ∈ zone a U)
    (hd : |z (back a U x) - (x 0 + u (back a U x))| ≤ D) (j : Axis) :
    accuracy (physical a U (squareField z)) (physical a U w) j x D := by
  let y := back a U x
  have hy : y ∈ box := hx
  have hb := beta_bounds hy
  have hw : w y = beta y * (y 0 + u y)^2 := by
    simpa [increment,lift,liftField,base,direction,forecast] using
      determined_seed h hc ((data_iff a U).mp hp) hy
  let t : Scalar := fun l => l 0 + u l
  have e : squareField t y = w y := hw.symm
  have ht : 0 ≤ t y := add_nonneg hy.1 (h.nonneg y hy)
  have hu : 2 * t y ≤ 3 := by unfold t; linarith only [hy.2.1,hs y hy]
  change |z y - t y| ≤ D at hd
  have hd' := (abs_nonneg _).trans hd
  refine ⟨rfl,?_,?_⟩
  · have he := square_error ((abs_sub_comm _ _).le.trans hd)
    rw [abs_of_nonneg ht,abs_sub_comm] at he
    change |base j + direction j * squareField z y + a^2*x 0 -
      (base j + direction j * w y + a^2*x 0)| ≤ _
    rw [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,← e,← mul_sub,
      squareField,squareField,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hb.1]
    exact (mul_le_of_le_one_left (mul_nonneg hb.1 (abs_nonneg _))
      (direction_limit j)).trans ((mul_le_of_le_one_left (abs_nonneg _) hb.2).trans
        (he.trans (mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) hd')))
  · have ex : (physical a U w).input () x j =
        (physical a U (squareField t)).input () x j := by
      simp only [physical,material,carried,show squareField t (back a U x) = w (back a U x) from e]
    rw [ex,actual_input a U j z hx,actual_input a U j t hx,← mul_sub,← mul_sub,
      abs_mul,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb.1)]
    exact (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by norm_num) hb.1) (abs_nonneg _))
      (direction_limit j)).trans ((mul_le_mul_of_nonneg_left
        ((abs_abs_sub_abs_le_abs_sub _ _).trans hd) (mul_nonneg (by norm_num) hb.1)).trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hb.2) hd'))

theorem moving_certificate (h : Schedule u) (hs : ∀ x ∈ box, u x ≤ 1/2)
    (hc : seedDense u) (hp : Data a U u w) {z : Scalar} {δ ε : ℝ}
    (hz : Approximate u z δ ε) (he : 0 ≤ ε) :
    ∀ x ∈ zone a U, ∀ j, accuracy (physical a U (squareField z)) (physical a U w) j x (δ+ε) := by
  intro x hx
  have hy : back a U x ∈ box := hx
  exact moving_state a U h hs hc hp hx ((amplitude_bound h hz hy).trans
    (add_le_add (le_refl δ) (mul_le_of_le_one_right he hy.2.1)))

theorem moving_error (h : Schedule u) (hs : ∀ x ∈ box, u x ≤ 1/2)
    (hc : seedDense u) (hp : Data a U u w) {z : Scalar} {δ ε : ℝ}
    (hz : Approximate u z δ ε) (he : 0 ≤ ε) (j : Axis) {x : X} (hx : x ∈ zone a U) :
    |(reconstructed z j (back a U x) + a^2*x 0) - ((physical a U w).field () j).e x| ≤
      (δ+ε)*(3+(δ+ε)) := by
  exact (moving_certificate a U h hs hc hp hz he x hx j).2.1

end Kasumi.Evolve.Moving
#print axioms Kasumi.Evolve.Moving.back_push
#print axioms Kasumi.Evolve.Moving.push_back
#print axioms Kasumi.Evolve.Moving.smooth_back
#print axioms Kasumi.Evolve.Moving.smooth_push
#print axioms Kasumi.Evolve.Moving.swept
#print axioms Kasumi.Evolve.Moving.zone_closed
#print axioms Kasumi.Evolve.Moving.zone_dense
#print axioms Kasumi.Evolve.Moving.material_gradient
#print axioms Kasumi.Evolve.Moving.motion_rate
#print axioms Kasumi.Evolve.Moving.carried_c1
#print axioms Kasumi.Evolve.Moving.along_material
#print axioms Kasumi.Evolve.Moving.thermal_c1
#print axioms Kasumi.Evolve.Moving.total_c1
#print axioms Kasumi.Evolve.Moving.thermal_rate
#print axioms Kasumi.Evolve.Moving.point_eq
#print axioms Kasumi.Evolve.Moving.laws
#print axioms Kasumi.Evolve.Moving.zero_integral
#print axioms Kasumi.Evolve.Moving.variation
#print axioms Kasumi.Evolve.Moving.all_regular
#print axioms Kasumi.Evolve.Moving.exact_flow
#print axioms Kasumi.Evolve.Moving.reverse_equation
#print axioms Kasumi.Evolve.Moving.smooth_of_solution
#print axioms Kasumi.Evolve.Moving.exact_iff
#print axioms Kasumi.Evolve.Moving.transported_value
#print axioms Kasumi.Evolve.Moving.on_shape
#print axioms Kasumi.Evolve.Moving.data_iff
#print axioms Kasumi.Evolve.Moving.to_data
#print axioms Kasumi.Evolve.Moving.same_at
#print axioms Kasumi.Evolve.Moving.same_traces
#print axioms Kasumi.Evolve.Moving.moving_ibvp
#print axioms Kasumi.Evolve.Moving.moving_gap
#print axioms Kasumi.Evolve.Moving.rotation
#print axioms Kasumi.Evolve.Moving.moving_sharp
#print axioms Kasumi.Evolve.Moving.actual_input
#print axioms Kasumi.Evolve.Moving.moving_state
#print axioms Kasumi.Evolve.Moving.moving_certificate
#print axioms Kasumi.Evolve.Moving.moving_error
