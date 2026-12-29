import ImpactLayer

/-! A transported tangential velocity in a stiffened fluid. The affine
normal rescaling matches its trace across a moving front. The resulting
vorticity is calculated from the Eulerian velocity gradient of each layer. -/
noncomputable section
namespace Kasumi.Impact.Pulse
open Coupled Finset

structure Carried (u : ℝ) (w : Scalar) : Prop where
  smooth : ContDiff ℝ 2 w
  transport : ∀ z, dx 0 w z + u * dx 1 w z = 0
  transverse : ∀ z, dx 3 w z = 0

def body (g : StiffPhase.EOS) (ρ P u : ℝ) (w : Scalar) : Body where
  ρ := fun _ => ρ
  p := fun _ => P - g.pInf
  e := fun _ => (P / (g.γ - 1) + g.pInf) / ρ + g.q
  θ := fun _ => P / ((g.γ - 1) * ρ) / g.cv
  v := fun z => axial u (w z)
  F := fun z i j => eye i j + if i = 2 then z 0 * dx j.succ w z else 0
  μ := fun _ => 0
  ζ := fun _ => 0
  q := fun _ => 0
  W := fun _ => 0
  P := fun _ _ _ => 0
  solid := false

def pulse (f : ℝ → ℝ) (k u a : ℝ) : Scalar :=
  fun z => f (k * (z 1 - u * z 0 - a) + a)

def omega (w : Scalar) : Scalar := fun z => -dx 1 w z

theorem zero (u : ℝ) : Carried u 0 := by
  refine ⟨contDiff_const,fun z => ?_,fun z => ?_⟩ <;> simp [dx]

theorem pulse_smooth (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (k u a : ℝ) :
    ContDiff ℝ 2 (pulse f k u a) := by
  refine hf.comp (f := fun z : X => k * (z 1 - u * z 0 - a) + a) ?_
  exact (contDiff_const.mul (((contDiff_apply ℝ ℝ (1 : Slot)).sub
    (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Slot)))).sub contDiff_const)).add contDiff_const

theorem pulse_dx (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (k u a : ℝ) (z : X) (i : Slot) :
    dx i (pulse f k u a) z = deriv f (k * (z 1 - u * z 0 - a) + a) *
      (k * (basis i 1 - u * basis i 0)) := by
  have h := along ((pulse_smooth f hf k u a).differentiable (by norm_num) z) i
  have coord (j : Slot) : HasDerivAt (fun t => ray i z t j) (basis i j) 0 := by
    simpa [ray] using ((hasDerivAt_id' (0 : ℝ)).mul_const (basis i j)).const_add (z j)
  have inner := ((((coord 1).sub ((coord 0).const_mul u)).sub_const a).const_mul k).add_const a
  rw [h.unique ((hf.differentiable (by norm_num) _).hasDerivAt.comp 0 inner),ray_zero]

theorem carried (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (k u a : ℝ) :
    Carried u (pulse f k u a) := by
  refine ⟨pulse_smooth f hf k u a,fun z => ?_,fun z => ?_⟩
  · simp +decide [pulse_dx f hf,basis,Pi.single_apply]
    ring
  · simp +decide [pulse_dx f hf,basis,Pi.single_apply]

theorem pulse_omega (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (k u a : ℝ) (z : X) :
    omega (pulse f k u a) z = -deriv f (k * (z 1 - u * z 0 - a) + a) * k := by
  simp +decide [omega,pulse_dx f hf,basis,Pi.single_apply]

theorem match_argument {r s uD uU a : ℝ} {z : X} (h : r * (s - uD) = s - uU)
    (hz : z 1 = s * z 0 + a) :
    r * (z 1 - uD * z 0 - a) + a = 1 * (z 1 - uU * z 0 - a) + a := by
  rw [hz]
  linear_combination z 0 * h

theorem match_value (f : ℝ → ℝ) {r s uD uU a : ℝ} {z : X} (h : r * (s - uD) = s - uU)
    (hz : z 1 = s * z 0 + a) :
    pulse f r uD a z = pulse f 1 uU a z :=
  congrArg f (match_argument h hz)

theorem match_omega (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) {r s uD uU a : ℝ} {z : X}
    (h : r * (s - uD) = s - uU) (hz : z 1 = s * z 0 + a) :
    omega (pulse f r uD a) z = r * omega (pulse f 1 uU a) z := by
  rw [pulse_omega f hf,pulse_omega f hf,match_argument h hz]
  ring

theorem curl {b : Body} {ρ u p : ℝ} {w : Scalar} (hb : Layer b ρ u p w) (z : X) :
    grad b z 0 2 - grad b z 2 0 = omega w z := by
  simp [grad,hb.velocity,axial,omega,dx]

theorem stress_eq (g : StiffPhase.EOS) (ρ P u : ℝ) (w : Scalar) (z : X) (i j : Axis) :
    stress (body g ρ P u w) z i j = if i = j then -(P - g.pInf) else 0 := by
  simp [stress,body,elastic]

theorem gas (g : StiffPhase.EOS) {ρ P : ℝ} (hr : 0 < ρ) (hp : 0 < P)
    (u : ℝ) (w : Scalar) (z : X) :
    Seam.Gas g (body g ρ P u w) z ⟨ρ,P,axial u (w z),hr,hp⟩ := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,stress_eq g ρ P u w z,rfl⟩
  simp only [body,FrontHeat.U,mul_add,mul_div_cancel₀ _ hr.ne']

theorem temperature (g : StiffPhase.EOS) {ρ P : ℝ} (hr : 0 < ρ) (hp : 0 < P)
    (u : ℝ) (w : Scalar) (z : X) : 0 < (body g ρ P u w).θ z :=
  div_pos (div_pos hp (mul_pos (sub_pos.mpr g.exponent) hr)) g.capacity

theorem vel_smooth (g : StiffPhase.EOS) (ρ P : ℝ) {u : ℝ} {w : Scalar}
    (hw : Carried u w) (i : Axis) :
    ContDiff ℝ 1 (fun x => (body g ρ P u w).v x i) := by
  fin_cases i
  · exact contDiff_const (c := u)
  · exact contDiff_const (c := (0 : ℝ))
  · exact hw.smooth.of_le (by norm_num)

theorem traction_const (g : StiffPhase.EOS) {ρ P : ℝ} (hr : 0 < ρ) (hp : 0 < P)
    (u : ℝ) (w : Scalar) (i : Axis) (k : Slot) (z : X) :
    traction (body g ρ P u w) i k z = traction (body g ρ P u w) i k 0 := by
  cases k using Fin.cases with
  | zero => rfl
  | succ j =>
    simp only [traction,Fin.cases_succ,(gas g hr hp u w z).inviscid,
      (gas g hr hp u w 0).inviscid]
    rfl

theorem smooth (g : StiffPhase.EOS) {ρ P : ℝ} (hr : 0 < ρ) (hp : 0 < P)
    {u : ℝ} {w : Scalar} (hw : Carried u w) :
    (∀ k, ContDiff ℝ 1 (mass (body g ρ P u w) k)) ∧
    (∀ i k, ContDiff ℝ 1 (momentum (body g ρ P u w) i k)) ∧
    (∀ k, ContDiff ℝ 1 (total (body g ρ P u w) k)) ∧
    (∀ k, ContDiff ℝ 1 (thermal (body g ρ P u w) k)) := by
  let b := body g ρ P u w
  have hv := vel_smooth g ρ P hw
  have hm (k : Slot) : ContDiff ℝ 1 (mass b k) := by
    cases k using Fin.cases with
    | zero => exact contDiff_const (c := ρ * 1)
    | succ j => exact (contDiff_const (c := ρ)).mul (hv j)
  have ht (i : Axis) (k : Slot) : ContDiff ℝ 1 (traction b i k) := by
    rw [show traction b i k = fun _ => traction b i k 0 from
      funext (traction_const g hr hp u w i k)]
    exact contDiff_const
  have hq (i : Axis) (k : Slot) : ContDiff ℝ 1 (momentum b i k) :=
    ((hm k).mul (hv i)).sub (ht i k)
  have he : ContDiff ℝ 1 b.e := contDiff_const
  have hu (k : Slot) : ContDiff ℝ 1 (thermal b k) := by
    refine ((hm k).mul he).add ?_
    cases k using Fin.cases <;> exact contDiff_const (c := (0 : ℝ))
  have hk : ContDiff ℝ 1 (kinetic b) :=
    (ContDiff.sum (s := univ) fun i _ => (hv i).pow 2).div_const _
  refine ⟨hm,hq,fun k => ?_,hu⟩
  exact ((hu k).add ((hm k).mul ((contDiff_const (c := (0 : ℝ))).sub hk))).add
    (ContDiff.sum (s := univ) fun i _ => (hq i k).mul (hv i))

theorem regular (g : StiffPhase.EOS) {ρ P : ℝ} (hr : 0 < ρ) (hp : 0 < P)
    {u : ℝ} {w : Scalar} (hw : Carried u w) (z : X) :
    Regular (body g ρ P u w) z := by
  obtain ⟨hm,hq,he,hu⟩ := smooth g hr hp hw
  refine ⟨potential_zero,fun i => (vel_smooth g ρ P hw i).differentiable le_rfl z,?_,
    fun k => (hm k).differentiable le_rfl z,
    fun i k => (hq i k).differentiable le_rfl z,
    fun k => (hu k).differentiable le_rfl z,
    fun k => (he k).differentiable le_rfl z⟩
  intro i j
  by_cases hi : i = 2
  · simp only [body,hi,if_true]
    exact ((differentiableAt_apply (0 : Slot) z).mul
      (Chart.diff_dx hw.smooth.contDiffAt j.succ)).const_add _
  · simp only [body,if_neg hi]
    exact differentiableAt_const _

def material (u : ℝ) (w f : Scalar) (z : X) : ℝ :=
  dx 0 f z + u * dx 1 f z + w z * dx 3 f z

theorem material_zero {u : ℝ} {w : Scalar} (hw : Carried u w) (z : X) :
    material u w w z = 0 := by
  simp only [material,hw.transport,hw.transverse,mul_zero,add_zero]

/-- The spatial variation is transported as well. This follows by
differentiating the first-order equations and interchanging derivatives. -/
theorem material_dx {u : ℝ} {w : Scalar} (hw : Carried u w) (z : X) (j : Slot) :
    material u w (dx j w) z = 0 := by
  have d (k : Slot) := along (Chart.diff_dx (z := z) hw.smooth.contDiffAt k) j
  have ht := (d 0).add ((d 1).const_mul u)
  have hs := d 3
  simp only [hw.transport] at ht
  simp only [hw.transverse] at hs
  rw [material,Chart.mixed hw.smooth.contDiffAt 0 j,Chart.mixed hw.smooth.contDiffAt 1 j,
    Chart.mixed hw.smooth.contDiffAt 3 j,ht.unique (hasDerivAt_const _ _),
    hs.unique (hasDerivAt_const _ _),mul_zero,add_zero]

theorem contraction (g : StiffPhase.EOS) (ρ P u : ℝ) (w f : Scalar) (z : X) :
    (∑ k, mass (body g ρ P u w) k z * dx k f z) = ρ * material u w f z := by
  rw [Fin.sum_univ_four]
  change ρ * 1 * dx 0 f z + ρ * u * dx 1 f z + ρ * 0 * dx 2 f z +
    ρ * w z * dx 3 f z = _
  unfold material
  ring

theorem dF_last (g : StiffPhase.EOS) (ρ P : ℝ) {u : ℝ} {w : Scalar}
    (hw : Carried u w) (z : X) (j : Axis) (k : Slot) :
    dF (body g ρ P u w) k z 2 j =
      z 0 * dx k (dx j.succ w) z + dx j.succ w z * basis k 0 := by
  have hd := Chart.diff_dx (z := z) hw.smooth.contDiffAt j.succ
  change (fderiv ℝ (fun y : X => eye 2 j + y 0 * dx j.succ w y) z) (basis k) = _
  rw [fderiv_const_add]
  rw [fderiv_mul (differentiableAt_apply (0 : Slot) z) hd,
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Slot) z).fderiv]
  simp [dx]

theorem volume (g : StiffPhase.EOS) (ρ P : ℝ) {u : ℝ} {w : Scalar}
    (hw : Carried u w) (z : X) : jac ((body g ρ P u w).F z) = 1 := by
  have hs : dx (2 : Axis).succ w z = 0 := hw.transverse z
  simp +decide [jac,Matrix.det_fin_three,body,eye,hs,hw.transverse]

theorem gradient (g : StiffPhase.EOS) (ρ P u : ℝ) (w : Scalar) (z : X) (i j : Axis) :
    grad (body g ρ P u w) z i j = if i = 2 then dx j.succ w z else 0 := by
  fin_cases i <;> simp +decide [grad,body,axial,dx]

theorem stretch_eq (g : StiffPhase.EOS) (ρ P : ℝ) {u : ℝ} {w : Scalar}
    (hw : Carried u w) (z : X) (i j : Axis) :
    stretch (grad (body g ρ P u w) z) ((body g ρ P u w).F z) i j =
      if i = 2 then dx j.succ w z else 0 := by
  have hs : dx (2 : Axis).succ w z = 0 := hw.transverse z
  simp only [stretch,Fin.sum_univ_three,gradient]
  by_cases hi : i = 2
  · fin_cases j <;> simp +decide [hi,body,eye,hs,hw.transverse]
  · simp [hi]

theorem mass_eq (g : StiffPhase.EOS) (ρ P u : ℝ) (w : Scalar) (k : Slot) (z : X) :
    mass (body g ρ P u w) k z = ρ * ![1,u,0,w z] k := by
  fin_cases k <;> rfl

theorem kinematics (g : StiffPhase.EOS) (ρ P : ℝ) {u : ℝ} {w : Scalar}
    (hw : Carried u w) (z : X) (i j : Axis) :
    advect (body g ρ P u w) z i j =
      ρ * stretch (grad (body g ρ P u w) z) ((body g ρ P u w).F z) i j := by
  rw [stretch_eq g ρ P hw,advect]
  by_cases hi : i = 2
  · subst i
    have ht := material_dx hw z j.succ
    unfold material at ht
    rw [Fin.sum_univ_four]
    simp only [dF_last g ρ P hw]
    simp +decide [basis,Pi.single_apply,mass_eq]
    linear_combination ρ * z 0 * ht
  · simp [dF,body,hi,dx]

theorem continuity (g : StiffPhase.EOS) (ρ P : ℝ) {u : ℝ} {w : Scalar}
    (hw : Carried u w) (z : X) : divergence (mass (body g ρ P u w)) z = 0 := by
  rw [divergence,Fin.sum_univ_four]
  change dx 0 (fun _ => ρ * 1) z + dx 1 (fun _ => ρ * u) z +
    dx 2 (fun _ => ρ * 0) z + dx 3 (fun x => ρ * w x) z = 0
  rw [Chart.product (differentiableAt_const _) (hw.smooth.differentiable (by norm_num) z) 3,
    hw.transverse]
  simp [dx]

theorem conserved (g : StiffPhase.EOS) {ρ P : ℝ} (hr : 0 < ρ) (hp : 0 < P)
    {u : ℝ} {w : Scalar} (hw : Carried u w) (z : X) {C : Current} {f : Scalar}
    (hd : ∀ k, DifferentiableAt ℝ (C k) z) (hf : DifferentiableAt ℝ f z)
    (ha : material u w f z = 0) (c : Slot → ℝ)
    (hc : ∀ k x, C k x = mass (body g ρ P u w) k x * f x + c k) :
    divergence C z = 0 := by
  let b := body g ρ P u w
  have d (k : Slot) : dx k (C k) z =
      dx k (mass b k) z * f z + mass b k z * dx k f z := by
    have a := along (hd k) k
    simp only [hc] at a
    have t := ((along ((regular g hr hp hw z).m k) k).mul (along hf k)).add_const (c k)
    rw [a.unique t,ray_zero]
  rw [divergence]
  simp only [d,sum_add_distrib,←sum_mul]
  change divergence (mass b) z * f z + _ = 0
  rw [continuity g ρ P hw,contraction g ρ P u w f z,ha,zero_mul,mul_zero,add_zero]

theorem impulse (g : StiffPhase.EOS) {ρ P : ℝ} (hr : 0 < ρ) (hp : 0 < P)
    {u : ℝ} {w : Scalar} (hw : Carried u w) (z : X) (i : Axis) :
    divergence (momentum (body g ρ P u w) i) z = 0 := by
  have h := regular g hr hp hw z
  refine conserved g hr hp hw z (h.p i) (h.velocity i) ?_
    (fun k => -traction (body g ρ P u w) i k 0) ?_
  · fin_cases i
    · simp [material,body,axial,dx]
    · simp [material,body,axial,dx]
    · exact material_zero hw z
  · intro k x
    rw [momentum,traction_const g hr hp u w i k x,sub_eq_add_neg]

theorem thermal_zero (g : StiffPhase.EOS) {ρ P : ℝ} (hr : 0 < ρ) (hp : 0 < P)
    {u : ℝ} {w : Scalar} (hw : Carried u w) (z : X) :
    divergence (thermal (body g ρ P u w)) z = 0 := by
  have he : DifferentiableAt ℝ (body g ρ P u w).e z := differentiableAt_const _
  refine conserved g hr hp hw z (regular g hr hp hw z).u he ?_ (fun _ => 0) ?_
  · simp [material,body,dx]
  · intro k x
    cases k using Fin.cases <;> rfl

theorem work_zero (g : StiffPhase.EOS) (ρ P : ℝ) {u : ℝ} {w : Scalar}
    (hw : Carried u w) (z : X) : reversible (body g ρ P u w) z = 0 := by
  have hs : dx (2 : Axis).succ w z = 0 := hw.transverse z
  simp +decide [reversible,trace,Fin.sum_univ_three,gradient,hs,hw.transverse]

theorem viscosity_zero (g : StiffPhase.EOS) (ρ P u : ℝ) (w : Scalar) (z : X) :
    viscosity (body g ρ P u w) z = 0 := by
  simp [viscosity,diss,body]

theorem equations (g : StiffPhase.EOS) {ρ P : ℝ} (hr : 0 < ρ) (hp : 0 < P)
    {u : ℝ} {w : Scalar} (hw : Carried u w) (z : X) :
    Equations (body g ρ P u w) z 0 0 := by
  have h := regular g hr hp hw z
  refine ⟨h,hr,le_rfl,le_rfl,continuity g ρ P hw z,?_,?_,kinematics g ρ P hw z⟩
  · intro i
    simp [impulse g hr hp hw]
  · have hP : (body g ρ P u w).P = fun _ _ _ => 0 := rfl
    rw [Coupled.transport h,stress_power]
    simp [thermal_zero g hr hp hw,continuity g ρ P hw,impulse g hr hp hw,
      work_zero g ρ P hw,viscosity_zero,hP,contract]

theorem layer (g : StiffPhase.EOS) {ρ P : ℝ} (hr : 0 < ρ) (hp : 0 < P)
    {u : ℝ} {w : Scalar} (hw : Carried u w) :
    Layer (body g ρ P u w) ρ u (P - g.pInf) w := by
  refine ⟨equations g hr hp hw,fun _ => rfl,fun _ => rfl,?_,fun _ => rfl,
    work_zero g ρ P hw,viscosity_zero g ρ P u w⟩
  intro z i
  rw [stress_eq]
  fin_cases i <;> simp +decide [axis]

end Kasumi.Impact.Pulse
#print axioms Kasumi.Impact.Pulse.zero
#print axioms Kasumi.Impact.Pulse.pulse_smooth
#print axioms Kasumi.Impact.Pulse.pulse_dx
#print axioms Kasumi.Impact.Pulse.carried
#print axioms Kasumi.Impact.Pulse.pulse_omega
#print axioms Kasumi.Impact.Pulse.match_argument
#print axioms Kasumi.Impact.Pulse.match_value
#print axioms Kasumi.Impact.Pulse.match_omega
#print axioms Kasumi.Impact.Pulse.curl
#print axioms Kasumi.Impact.Pulse.stress_eq
#print axioms Kasumi.Impact.Pulse.gas
#print axioms Kasumi.Impact.Pulse.temperature
#print axioms Kasumi.Impact.Pulse.vel_smooth
#print axioms Kasumi.Impact.Pulse.traction_const
#print axioms Kasumi.Impact.Pulse.smooth
#print axioms Kasumi.Impact.Pulse.regular
#print axioms Kasumi.Impact.Pulse.material_zero
#print axioms Kasumi.Impact.Pulse.material_dx
#print axioms Kasumi.Impact.Pulse.contraction
#print axioms Kasumi.Impact.Pulse.dF_last
#print axioms Kasumi.Impact.Pulse.volume
#print axioms Kasumi.Impact.Pulse.gradient
#print axioms Kasumi.Impact.Pulse.stretch_eq
#print axioms Kasumi.Impact.Pulse.mass_eq
#print axioms Kasumi.Impact.Pulse.kinematics
#print axioms Kasumi.Impact.Pulse.continuity
#print axioms Kasumi.Impact.Pulse.conserved
#print axioms Kasumi.Impact.Pulse.impulse
#print axioms Kasumi.Impact.Pulse.thermal_zero
#print axioms Kasumi.Impact.Pulse.work_zero
#print axioms Kasumi.Impact.Pulse.viscosity_zero
#print axioms Kasumi.Impact.Pulse.equations
#print axioms Kasumi.Impact.Pulse.layer
