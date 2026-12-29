import ImpactSoftForwardContrast

/-! For a liquid of known equation of state the quarter test is an
explicit lower bound on density. This density is strictly less than
one quarter of the matching density. Both sensor gains can therefore
be compared with fixed reference receivers. -/
noncomputable section
namespace Kasumi.Impact.Echo

def quarterDensity (o : Shot) (R : Fluid) :=
  required R (o.d/4) (quarterLevel o)

theorem quarter_density_pos (o : Shot) (R : Fluid) : 0 < quarterDensity o R :=
  required_pos R (quarter_test_pressure o).1 ((piston_pos o).trans (quarter_level_lt o))

def quarterReference (o : Shot) (R : Fluid) :=
  receiver R (quarterDensity o R) (quarter_density_pos o R)

def quarterReferenceGain (o : Shot) (R : Fluid) (L : Load) :=
  stiffGain (quarterReference o R) L (stiffRise o) (o.rise.trans (stiff_rise_gt o)).le

theorem quarter_reference_gain_pos (o : Shot) (R : Fluid) (L : Load) :
    0 < quarterReferenceGain o R L :=
  stiff_gain_pos _ _ _

theorem quarter_density_iff (o : Shot) (R : Fluid) :
    quarterGate o R.load ↔ quarterDensity o R ≤ R.ρ := by
  have hx := (quarter_test_pressure o).1
  have hv := (piston_pos o).trans (quarter_level_lt o)
  have hz := R.Z_pos hx.le
  rw [quarterGate,Load.v,Fluid.load_Z,div_le_iff₀ hz,quarterDensity,required,
    div_le_iff₀ (R.K_pos hx.le),←R.Z_sq hx.le,sq_le_sq₀ (div_pos hx hv).le hz.le,
    div_le_iff₀' hv]

theorem quarter_density_strict (o : Shot) (R : Fluid) :
    quarterDensity o R < required R o.d o.piston / 4 := by
  have hx := (quarter_test_pressure o).1
  have hp := piston_pos o
  have hv := hp.trans (quarter_level_lt o)
  have hr : R.K o.d < 4 * R.K (o.d/4) := by
    unfold Fluid.K
    linarith only [R.A_pos]
  refine (div_lt_div_of_pos_right ((sq_lt_sq₀ (div_pos hx hv).le (div_pos hx hp).le).mpr
    (div_lt_div_of_pos_left hx hp (quarter_level_lt o))) (R.K_pos hx.le)).trans ?_
  calc
    _ = (o.d/o.piston)^2/(16 * R.K (o.d/4)) := by rw [←div_div]; ring
    _ < (o.d/o.piston)^2/(4 * R.K o.d) :=
      div_lt_div_of_pos_left (sq_pos_of_pos (div_pos o.rise hp))
        (mul_pos (by norm_num) (R.K_pos o.rise.le)) (by linarith only [hr])
    _ = _ := by rw [mul_comm (4:ℝ),←div_div]; rfl

variable {o : Shot} {R a b : Fluid} {L : Load} {σ c D : ℝ}

theorem quarter_read_cap (ha : Fits o a) (hb : Fits o b) (hq : quarterGate o R.load) (L : Load) :
    |read o a R L - read o b R L| ≤
      quarterReferenceGain o R L * |signal o R.load a - signal o R.load b| := by
  have hd := (o.rise.trans (stiff_rise_gt o)).le
  have hg := stiff_receiver_gain (R := R) L hd (quarter_density_pos o R) R.density
    ((quarter_density_iff o R).mp hq)
  exact (stiff_transfer_forward (i := (incident o a).transmit R)
    (j := (incident o b).transmit R) L rfl (stiff_cap ha R.load) (stiff_cap hb R.load)).trans
    (mul_le_mul_of_nonneg_right hg (abs_nonneg _))

theorem transfer_density_mono (R : Fluid) (L : Load) (hd : 0 ≤ D)
    (hσ : 0 < σ) (h : R.ρ ≤ σ) :
    transferFactor R L D hd ≤ transferFactor (receiver R σ hσ) L D hd := by
  let V := receiver R σ hσ
  have hz : R.Z D ≤ V.Z D :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h (R.K_pos hd).le)
  have hc : R.Z D * (R.post D hd).c = V.Z D * (V.post D hd).c := by
    rw [←sq_eq_sq₀ (mul_pos (R.Z_pos hd) (Fluid.c_pos _)).le
      (mul_pos (V.Z_pos hd) (Fluid.c_pos _)).le,mul_pow,mul_pow,R.Z_sq hd,V.Z_sq hd,
      sound_level,sound_level]
    change R.ρ*R.K D*(R.g.γ/R.ρ * R.level D) = σ*R.K D*(R.g.γ/σ * R.level D)
    have hr := R.density
    field_simp
    ring
  rw [transferFactor,transferFactor,mul_add,mul_add,←mul_div_assoc,
    ←mul_div_assoc (2 * (receiver R σ hσ).Z D),mul_assoc 2 (R.Z D),hc,←mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz zero_le_two) (one_div_pos.mpr (L.Z_pos le_rfl)).le)

theorem transfer_reference_cap (h : 1 ≤ c) (hz : R.load.Z o.d ≤ c*o.Z) (L : Load) :
    stiffTransfer o R L ≤ c * stiffTransfer o (stiffReference o R) L := by
  rcases le_or_gt (R.load.Z o.d) o.Z with hs|hs
  · have hr : R.ρ ≤ required R o.d o.piston := by
      rw [required,Shot.piston,div_div_eq_mul_div,mul_div_cancel_left₀ _ o.rise.ne',
        le_div_iff₀ (R.K_pos o.rise.le),←R.Z_sq o.rise.le,←R.load_Z]
      exact (sq_le_sq₀ (R.load.Z_pos o.rise.le).le o.Z_pos.le).mpr hs
    exact (transfer_density_mono R L _ (stiffReference o R).density hr).trans
      (le_mul_of_one_le_left (stiff_transfer_pos o (stiffReference o R) L).le h)
  exact stiff_reference_transfer hs hz L

/-- Any fixed positive density floor suffices for the joint upper
estimate, including the region where the quarter test can fail. -/
theorem relative_joint_upper (ha : Fits o a) (hb : Fits o b) (R : Fluid)
    {ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (h : σ ≤ ρ) (L : Load) :
    let V := receiver R ρ hρ
    let B := stiffGain (receiver R σ hσ) L (stiffRise o) (o.rise.trans (stiff_rise_gt o)).le
    stiffJoint o b a V L ≤ (1+B) *
      (contrastUpper o * (relativeMismatch o V.load * |a.g.γ-b.g.γ|)) := by
  intro V B
  have hd := (o.rise.trans (stiff_rise_gt o)).le
  have hg := stiff_receiver_gain (R := R) L hd hσ hρ h
  have hv := (stiff_transfer_forward (i := (incident o a).transmit V)
    (j := (incident o b).transmit V) L rfl (stiff_cap ha V.load) (stiff_cap hb V.load)).trans
    (mul_le_mul_of_nonneg_right hg (abs_nonneg _))
  have hb' : 0 < B := stiff_gain_pos _ _ _
  refine (add_le_add_left hv _).trans ?_
  change |signal o V.load a - signal o V.load b| +
    B * |signal o V.load a - signal o V.load b| ≤ _
  rw [←one_add_mul,←mul_assoc (contrastUpper o)]
  exact mul_le_mul_of_nonneg_left (relative_upper ha hb V.load) (add_pos zero_lt_one hb').le

/-- The two pressures together have a uniform contrast estimate with
no upper bound on receiver density. -/
theorem relative_joint_contrast (ha : Fits o a) (hb : Fits o b) (hq : quarterGate o R.load)
    (L : Load) :
    let m := relativeMismatch o R.load * |a.g.γ-b.g.γ|
    let p := stiffJoint o b a R L
    contrastLower o * m ≤ p ∧
      p ≤ (1+quarterReferenceGain o R L) * (contrastUpper o * m) := by
  exact ⟨(relative_contrast ha hb hq).1.trans (le_add_of_nonneg_right (abs_nonneg _)),
    relative_joint_upper ha hb R (quarter_density_pos o R) R.density
      ((quarter_density_iff o R).mp hq) L⟩

/-- A secondary sensor alone has two-sided estimates on any specified
bounded impedance range above the quarter-test threshold. -/
theorem relative_read_contrast (ha : Fits o a) (hb : Fits o b) (hq : quarterGate o R.load)
    (hc : 1 ≤ c) (hz : R.load.Z o.d ≤ c*o.Z) (L : Load) :
    let m := relativeMismatch o R.load * |a.g.γ-b.g.γ|
    let p := |read o a R L-read o b R L|
    contrastLower o * m ≤ c * stiffTransfer o (stiffReference o R) L * p ∧
      p ≤ quarterReferenceGain o R L * (contrastUpper o * m) := by
  obtain ⟨hl,hu⟩ := relative_contrast ha hb hq
  exact ⟨hl.trans ((stiff_read_inverse hb ha R L).trans
    (mul_le_mul_of_nonneg_right (transfer_reference_cap hc hz L) (abs_nonneg _))),
    (quarter_read_cap ha hb hq L).trans
      (mul_le_mul_of_nonneg_left hu (quarter_reference_gain_pos o R L).le)⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.quarter_density_pos
#print axioms Kasumi.Impact.Echo.quarter_reference_gain_pos
#print axioms Kasumi.Impact.Echo.quarter_density_iff
#print axioms Kasumi.Impact.Echo.quarter_density_strict
#print axioms Kasumi.Impact.Echo.quarter_read_cap
#print axioms Kasumi.Impact.Echo.transfer_density_mono
#print axioms Kasumi.Impact.Echo.transfer_reference_cap
#print axioms Kasumi.Impact.Echo.relative_joint_upper
#print axioms Kasumi.Impact.Echo.relative_joint_contrast
#print axioms Kasumi.Impact.Echo.relative_read_contrast
