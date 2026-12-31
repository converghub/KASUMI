import ImpactSeparation

/-! Two soft densities, two independently chosen backing materials.
All inverse constants are functions of the recorded shot and receivers. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Real

variable {o : Shot} {L R : Load} {a b A B : Fluid} {k x y r s : ℝ}

theorem split_scale (A : Fluid) (hr : 0 < r) (hs : 0 < s) (x : ℝ) :
    Real.sqrt (s/r) * (receiver A r hr).load.Z x = (receiver A s hs).load.Z x := by
  rw [Fluid.load_Z,Fluid.load_Z,Fluid.Z,Fluid.Z,← Real.sqrt_mul (div_pos hs hr).le]
  change Real.sqrt (s/r * (r*A.K x)) = Real.sqrt (s*A.K x)
  rw [←mul_assoc,div_mul_cancel₀ _ hr.ne']

theorem split_design (A : Fluid) (hr : 0 < r) (h : r < s) (hu : s < required A o.d o.piston) :
    Separated o (receiver A r hr).load (receiver A s (hr.trans h)).load (Real.sqrt (s/r)) := by
  have hs := hr.trans h
  refine ⟨(by
      have e := Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hr).mpr h)
      rwa [Real.sqrt_one] at e),
    (split_scale A hr hs 0).le,(split_scale A hr hs o.d).le,?_⟩
  have he : o.d / o.piston = o.Z := by rw [Shot.piston,div_div_cancel₀ o.rise.ne']
  rw [required,he,lt_div_iff₀ (A.K_pos o.rise.le)] at hu
  rw [Fluid.load_Z,←sq_lt_sq₀ ((receiver A s hs).Z_pos o.rise.le).le o.Z_pos.le,
    Fluid.Z_sq _ o.rise.le]
  exact hu

theorem tolerance_mono (hl : L.Z o.d < o.Z) (hr : R.Z o.d < o.Z) (hx : x ≤ r) (hy : y ≤ s) :
    tolerance o L R x y ≤ tolerance o L R r s :=
  add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (slope_pos o L).le)
    (mismatch_pos hr).le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (slope_pos o R).le)
      (mismatch_pos hl).le)

theorem relay_control (ha : Fits o a) (hb : Fits o b) (h : A.load.Z o.d < o.Z) (L : Load) :
    |signal o A.load b-signal o A.load a| ≤
      transferFactor A L o.d o.rise.le * |relay o A L b-relay o A L a| :=
  transfer_inverse (i := (incident o b).transmit A) (j := (incident o a).transmit A)
    L rfl (soft_rise hb h).le (soft_rise ha h).le

def uncertainty (o : Shot) (A B : Fluid) (L R : Load) (k x y : ℝ) :=
  tolerance o A.load B.load (transferFactor A L o.d o.rise.le * x)
    (transferFactor B R o.d o.rise.le * y) / designGain o A.load B.load k

theorem heat_modulus (ha : Fits o a) (hb : Fits o b) (hw : |b.g.γ-a.g.γ| ≤ x) :
    |b.heat o.d-a.heat o.d| ≤ o.breadth x := by
  rw [ha.heat,hb.heat]
  exact o.diameter ha.allowed hb.allowed hw

theorem joint_readings (p : Separated o A.load B.load k) (ha : Fits o a) (hb : Fits o b)
    (hx : |relay o A L b-relay o A L a| ≤ x) (hy : |relay o B R b-relay o B R a| ≤ y) :
    let w := uncertainty o A B L R k x y
    |b.g.γ-a.g.γ| ≤ w ∧ |b.heat o.d-a.heat o.d| ≤ o.breadth w ∧
      |b.heat o.d-a.heat o.d| ≤ stiffThermal o*w := by
  intro w
  have ha' := separated_soft p
  have h : |b.g.γ-a.g.γ| ≤ w := by
    unfold w uncertainty
    rw [le_div_iff₀ (design_pos p),mul_comm]
    apply (joint_inverse p ha hb).trans
    exact tolerance_mono ha' p.soft
      ((relay_control ha hb ha' L).trans
        (mul_le_mul_of_nonneg_left hx (transferFactor_pos A L o.rise.le).le))
      ((relay_control ha hb p.soft R).trans
        (mul_le_mul_of_nonneg_left hy (transferFactor_pos B R o.rise.le).le))
  have hc := heat_modulus ha hb h
  exact ⟨h,hc,hc.trans (stiff_breadth o ((abs_nonneg _).trans h))⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.split_scale
#print axioms Kasumi.Impact.Echo.split_design
#print axioms Kasumi.Impact.Echo.tolerance_mono
#print axioms Kasumi.Impact.Echo.relay_control
#print axioms Kasumi.Impact.Echo.heat_modulus
#print axioms Kasumi.Impact.Echo.joint_readings
