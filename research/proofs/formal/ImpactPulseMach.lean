import ImpactPulse
import ImpactShock

/-! A bounded rational shear can prescribe a signed vorticity at a chosen
crossing while the laboratory Mach number throughout the incoming branch
stays arbitrarily close to its prescribed value. The incident normal Mach
number is set independently by the pressure step. -/
noncomputable section
namespace Kasumi.Impact.Pulse
open Coupled

def shape (x : ℝ) := x / (1 + x^2)

theorem shape_bound (x : ℝ) : |shape x| ≤ 1 / 2 := by
  have h : 0 < 1 + x^2 := by positivity
  rw [shape,abs_div,abs_of_pos h,div_le_iff₀ h]
  nlinarith only [sq_nonneg (|x| - 1),sq_abs x]

theorem shape_smooth : ContDiff ℝ 2 shape :=
  contDiff_id.div (contDiff_const.add (contDiff_id.pow 2))
    (fun x => (show 0 < 1 + x^2 by positivity).ne')

theorem shape_rate (x : ℝ) :
    HasDerivAt shape ((1 - x^2) / (1 + x^2)^2) x := by
  have i := hasDerivAt_id' x
  have hp : 1 + x^2 ≠ 0 := by positivity
  apply (i.div ((i.pow 2).const_add 1) hp).congr_deriv
  ring

theorem shape_slope (x : ℝ) : |deriv shape x| ≤ 1 := by
  have h : 0 < (1 + x^2)^2 := by positivity
  rw [(shape_rate x).deriv,abs_div,abs_of_pos h,div_le_iff₀ h,one_mul,abs_le]
  constructor <;> nlinarith only [sq_nonneg x,sq_nonneg (x^2)]

def profile (b v ε Ω : ℝ) (x : ℝ) := v - ε * shape (Ω / ε * (x - b))

theorem profile_bound (b v Ω : ℝ) {ε : ℝ} (he : 0 < ε) (x : ℝ) :
    |profile b v ε Ω x - v| < ε := by
  rw [profile,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos he]
  exact (mul_lt_of_lt_one_right he ((shape_bound _).trans_lt (by norm_num)))

theorem profile_smooth (b v ε Ω : ℝ) : ContDiff ℝ 2 (profile b v ε Ω) := by
  have hx : ContDiff ℝ 2 (fun x => Ω / ε * (x - b)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  exact contDiff_const.sub (contDiff_const.mul (shape_smooth.comp hx))

theorem profile_value (b v ε Ω : ℝ) : profile b v ε Ω b = v := by
  simp [profile,shape]

theorem profile_slope (b v Ω : ℝ) {ε : ℝ} (he : 0 < ε) (x : ℝ) :
    deriv (profile b v ε Ω) x = -Ω * deriv shape (Ω / ε * (x - b)) := by
  have hc := ((hasDerivAt_id' x).sub_const b).const_mul (Ω / ε)
  have hd := (shape_smooth.differentiable (by norm_num) _).hasDerivAt.comp x hc
  apply (((hd.const_mul ε).const_sub v).deriv).trans
  calc
    _ = -(ε * (Ω / ε)) * deriv shape (Ω / ε * (x - b)) := by ring
    _ = _ := by rw [mul_div_cancel₀ _ he.ne']

theorem profile_rate (b v Ω : ℝ) {ε : ℝ} (he : 0 < ε) :
    deriv (profile b v ε Ω) b = -Ω := by
  simp [profile_slope b v Ω he,(shape_rate 0).deriv]

theorem incoming_mach (A : Fluid) (v : ℝ) :
    FrontHeat.mach A.g (A.state 0 v) = |v| / A.c := by
  rw [A.mach,zero_pow (by norm_num),zero_add,Real.sqrt_sq_eq_abs]

theorem mach_bound (A : Fluid) {v M δ : ℝ} (hM : 0 ≤ M)
    (hv : |v - M * A.c| < δ * A.c) :
    |FrontHeat.mach A.g (A.state 0 v) - M| < δ := by
  have h := abs_abs_sub_abs_le_abs_sub v (M * A.c)
  rw [abs_of_nonneg (mul_nonneg hM A.c_pos.le)] at h
  have e : |v| / A.c - M = (|v| - M * A.c) / A.c := by
    rw [sub_div,mul_div_cancel_right₀ _ A.c_pos.ne']
  rw [incoming_mach,e,abs_div,abs_of_pos A.c_pos,div_lt_iff₀ A.c_pos]
  exact h.trans_lt hv

theorem prescribed_mach (A : Fluid) {M : ℝ} (hM : 0 ≤ M) :
    FrontHeat.mach A.g (A.state 0 (M * A.c)) = M := by
  rw [incoming_mach,abs_of_nonneg (mul_nonneg hM A.c_pos.le),mul_div_cancel_right₀ _ A.c_pos.ne']

def branch (A : Fluid) (u : ℝ) (w : Scalar) := body A.g A.ρ A.P u w

theorem branch_layer (A : Fluid) {u : ℝ} {w : Scalar} (hw : Carried u w) :
    Layer (branch A u w) A.ρ u A.p w := by
  simpa only [branch,Fluid.P,add_sub_cancel_right] using layer A.g A.density A.P_pos hw

theorem branch_gas (A : Fluid) (u : ℝ) (w : Scalar) (z : X) :
    Seam.Gas A.g (branch A u w) z (A.state u (w z)) :=
  gas A.g A.density A.P_pos u w z

def curl₂ (b : Body) (z : X) := grad b z 0 2 - grad b z 2 0

theorem curl_bound {b v Ω ε k : ℝ} (he : 0 < ε) (hk : 0 ≤ k) {u a ρ p : ℝ}
    {B : Body} (hb : Layer B ρ u p (pulse (profile b v ε Ω) k u a)) (z : X) :
    |curl₂ B z| ≤ k * |Ω| := by
  rw [curl₂,curl hb,pulse_omega _ (profile_smooth _ _ _ _),profile_slope b v Ω he,
    abs_mul,abs_neg,abs_mul,abs_neg,abs_of_nonneg hk,mul_comm _ k]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (abs_nonneg Ω) (shape_slope _)) hk

theorem strict_gain (A : Fluid) {d Ω : ℝ} (hd : 0 < d) (hΩ : Ω ≠ 0) :
    |Ω| < |A.r d * Ω| := by
  rw [abs_mul,abs_of_pos (A.r_pos hd.le)]
  exact lt_mul_of_one_lt_left (abs_pos.mpr hΩ) (A.r_gt hd)

/-- The full moving front, with both derivative traces computed from the
smooth bulk branches. The upstream normal velocity vanishes. -/
theorem transmission (A : Fluid) {d : ℝ} (hd : 0 < d) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (a : ℝ) :
    let B := A.post d hd.le
    let U := pulse f 1 0 a
    let D := pulse f (A.r d) (A.v d) a
    let L := branch B (A.v d) D
    let R := branch A 0 U
    Layer L B.ρ (A.v d) B.p D ∧ Layer R A.ρ 0 A.p U ∧
    ∀ z : X, z 1 = A.s d * z 0 + a →
      D z = U z ∧
      Seam.Gas A.g L z (B.state (A.v d) (D z)) ∧
      Seam.Gas A.g R z (A.state 0 (U z)) ∧
      FrontHeat.Oriented A.g axis (A.s d) (B.state (A.v d) (D z)) (A.state 0 (U z)) ∧
      curl₂ L z = A.r d * curl₂ R z := by
  have h : A.r d * (A.s d - A.v d) = A.s d - 0 := by rw [sub_zero,A.mass hd.le]
  have hl := branch_layer (A.post d hd.le) (carried f hf (A.r d) (A.v d) a)
  have hr := branch_layer A (carried f hf 1 0 a)
  refine ⟨hl,hr,fun z hz => ?_⟩
  have hv := match_value f h hz
  refine ⟨hv,branch_gas (A.post d hd.le) _ _ z,branch_gas A _ _ z,?_,?_⟩
  · dsimp only
    rw [hv]
    exact A.into_rest hd _
  · rw [curl₂,curl₂,curl hl,curl hr]
    exact match_omega f hf h hz

/-- M is prescribed at every crossing point at time t. Its error is below
δ everywhere upstream. N is the incident shock-relative normal Mach number.
No lower bound on δ depends on the signed vorticity Ω. Both global
vorticity bounds are attained at the prescribed crossing. -/
theorem realize (A : Fluid) {M N δ : ℝ} (hM : 0 ≤ M) (hN : 1 < N)
    (hδ : 0 < δ) (a t Ω : ℝ) :
    ∃ (d : ℝ) (hd : 0 < d) (f : ℝ → ℝ),
      A.s d / A.c = N ∧ ContDiff ℝ 2 f ∧
      let B := A.post d hd.le
      let U := pulse f 1 0 a
      let D := pulse f (A.r d) (A.v d) a
      let L := branch B (A.v d) D
      let R := branch A 0 U
      Layer L B.ρ (A.v d) B.p D ∧ Layer R A.ρ 0 A.p U ∧
      (∀ z, |FrontHeat.mach A.g (A.state 0 (U z)) - M| < δ ∧
        |curl₂ R z| ≤ |Ω| ∧ |curl₂ L z| ≤ A.r d * |Ω|) ∧
      (∀ z : X, z 1 = A.s d * z 0 + a →
        FrontHeat.Oriented A.g axis (A.s d) (B.state (A.v d) (D z)) (A.state 0 (U z)) ∧
        D z = U z ∧ curl₂ L z = A.r d * curl₂ R z) ∧
      ∀ z : X, z 1 = A.s d * z 0 + a → z 0 = t →
        FrontHeat.mach A.g (A.state 0 (U z)) = M ∧
        curl₂ R z = Ω ∧ curl₂ L z = A.r d * Ω ∧
        (Ω ≠ 0 → |curl₂ R z| < |curl₂ L z|) := by
  obtain ⟨hd,hn⟩ := A.realize hN
  let d := A.jumpFor N
  let b := A.s d * t + a
  let f := profile b (M * A.c) (δ * A.c) Ω
  have he := mul_pos hδ A.c_pos
  have hf : ContDiff ℝ 2 f := profile_smooth _ _ _ _
  obtain ⟨hl,hr,hj⟩ := transmission A hd f hf a
  refine ⟨d,hd,f,hn,hf,hl,hr,fun z => ?_,fun z hz => ?_,fun z hz ht => ?_⟩
  · refine ⟨mach_bound A hM (profile_bound b (M * A.c) Ω he _),?_,
      curl_bound he (A.r_pos hd.le).le hl z⟩
    simpa only [one_mul] using curl_bound he zero_le_one hr z
  · obtain ⟨hv,_,_,hfront,hw⟩ := hj z hz
    exact ⟨hfront,hv,hw⟩
  · have e : 1 * (z 1 - 0 * z 0 - a) + a = b := by
      rw [hz,ht,zero_mul,sub_zero,add_sub_cancel_right,one_mul]
    have hv : pulse f 1 0 a z = M * A.c := by
      rw [pulse,e]
      exact profile_value _ _ _ _
    have hw : curl₂ (branch A 0 (pulse f 1 0 a)) z = Ω := by
      rw [curl₂,curl hr,pulse_omega f hf,e,mul_one]
      exact (congrArg Neg.neg (profile_rate b (M * A.c) Ω he)).trans (neg_neg Ω)
    have hg := (hj z hz).2.2.2.2
    rw [hv,hg,hw]
    exact ⟨prescribed_mach A hM,rfl,rfl,strict_gain A hd⟩

end Kasumi.Impact.Pulse
#print axioms Kasumi.Impact.Pulse.shape_bound
#print axioms Kasumi.Impact.Pulse.shape_smooth
#print axioms Kasumi.Impact.Pulse.shape_rate
#print axioms Kasumi.Impact.Pulse.shape_slope
#print axioms Kasumi.Impact.Pulse.profile_bound
#print axioms Kasumi.Impact.Pulse.profile_smooth
#print axioms Kasumi.Impact.Pulse.profile_value
#print axioms Kasumi.Impact.Pulse.profile_slope
#print axioms Kasumi.Impact.Pulse.profile_rate
#print axioms Kasumi.Impact.Pulse.incoming_mach
#print axioms Kasumi.Impact.Pulse.mach_bound
#print axioms Kasumi.Impact.Pulse.prescribed_mach
#print axioms Kasumi.Impact.Pulse.branch_layer
#print axioms Kasumi.Impact.Pulse.branch_gas
#print axioms Kasumi.Impact.Pulse.curl_bound
#print axioms Kasumi.Impact.Pulse.strict_gain
#print axioms Kasumi.Impact.Pulse.transmission
#print axioms Kasumi.Impact.Pulse.realize
