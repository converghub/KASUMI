import shear_solution
import shear_hermite
import shear_moments
import release_motion

/-! Reconstruction of material motion with tangential slip. The label at
the common face is represented by its solid trace. Its water trace has
a distinct tangential displacement. -/
noncomputable section
namespace Kasumi.Antiplane
open Set Kasumi.Coupled

def displacement (v : Field) (t X : ℝ) := ∫ s in (0:ℝ)..t, v s X

theorem displacement_rate {v : Field} (hv : Regular v) (t X : ℝ) :
    HasDerivAt (fun s => displacement v s X) (v t X) t :=
  intervalIntegral.integral_hasDerivAt_right ((time_cont hv X).intervalIntegrable 0 t)
    (time_cont hv X).stronglyMeasurable.stronglyMeasurableAtFilter (time_cont hv X).continuousAt

def lateralVelocity (s : State) (t X : ℝ) :=
  if X < -0.5 then 0 else if X < 0 then s.u t X else if X ≤ 1 then s.v t X else 0

def lateralShift (s : State) := displacement (lateralVelocity s)

def position (b : Release.Branch) (s : State) (t : ℝ) :=
  Transmission.layered (Release.trajectory b t) (lateralShift s t) 1

theorem shift_layers (s : State) (t X : ℝ) :
    lateralShift s t X =
      if X < -0.5 then 0 else if X < 0 then displacement s.u t X
      else if X ≤ 1 then displacement s.v t X else 0 := by
  by_cases h : X < -0.5
  · simp [lateralShift,displacement,lateralVelocity,h]
  by_cases k : X < 0
  · simp [lateralShift,displacement,lateralVelocity,h,k]
  by_cases m : X ≤ 1 <;> simp [lateralShift,displacement,lateralVelocity,h,k,m]

theorem position_rate {s : State} {p : ℝ} (h : Model p s)
    (b : Release.Branch) (t : ℝ) (X : Vec) :
    HasDerivAt (fun r => position b s r X 1) (lateralVelocity s t (X 0)) t := by
  have hc : Continuous (fun r => lateralVelocity s r (X 0)) := by
    unfold lateralVelocity
    split
    · exact continuous_const
    split
    · exact time_cont h.water.vel _
    split
    · exact time_cont h.solid.vel _
    exact continuous_const
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter (hc.continuousAt (x := t))
  simpa [position,Transmission.layered,Pi.single_apply,lateralShift,displacement]
    using hd.const_add (X 1)

theorem position_injective (b : Release.Branch) (s : State) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Function.Injective (position b s t) := by
  have he : position b s t = Transmission.layered (Release.trajectory b t)
      (fun X => lateralShift s t X / t) t := by
    funext X
    unfold position Transmission.layered
    by_cases h : t = 0
    · simp [h,lateralShift,displacement]
    · rw [one_mul,mul_div_cancel₀ _ h]
  rw [he]
  exact Release.no_collision b _ ht

theorem moving_surface (b : Release.Branch) (s : State) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {X : Vec} (hs : X 0 = Release.edge) :
    position b s t X 0 = Release.surfaceAt b t := by
  simp [position,Transmission.layered,Pi.single_apply,hs,Release.material_surface b ht]

theorem trace_shifts {p : ℝ} (hp : p ∈ Ioo 1 1.3) :
    displacement (vf p unitPulse) 1 0 = (1+refl p)*(2/5) ∧
    displacement (vs p unitPulse) 1 0 = trans p*(2/5) ∧
    displacement (vs p unitPulse) 1 0 < displacement (vf p unitPulse) 1 0 := by
  have hf : displacement (vf p unitPulse) 1 0 = (1+refl p)*(2/5) := by
    rw [displacement,← pulse_mean,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    rw [(boundary_trace (p := p) pulse_support ht.1).1]
    ring
  have hs : displacement (vs p unitPulse) 1 0 = trans p*(2/5) := by
    rw [displacement,← pulse_mean,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    rw [(boundary_trace (p := p) pulse_support ht.1).2.2.1]
    ring
  exact ⟨hf,hs,by rw [hf,hs]; linarith only [(trans_range hp).1.2,(trans_range hp).2.1.1]⟩

theorem water_rates (p : ℝ) {f : ℝ → ℝ} (hc : ContDiff ℝ 1 f) (t X : ℝ) :
    dx (vf p f) t X = -4 * decay t * (deriv f (t-4*X) + deriv f (-t-4*X)
      - refl p * deriv f (t+4*X)) ∧
    dt (vf p f) t X = decay t * (deriv f (t-4*X) - deriv f (-t-4*X)
      + refl p * deriv f (t+4*X)) - (A f t X + B p f t X)/2 := by
  have hf := (contDiff_one_iff_deriv.mp hc).1
  have hd : HasDerivAt decay (-1/2) t := by
    apply (((hasDerivAt_id' t).div_const 2).const_sub 1).congr_deriv
    ring
  constructor
  · have hx := (hasDerivAt_id' X).const_mul 4
    have ha := (hf (t-4*X)).hasDerivAt.comp X (hx.const_sub t)
    have hb := (hf (-t-4*X)).hasDerivAt.comp X (hx.const_sub (-t))
    have he := (hf (t+4*X)).hasDerivAt.comp X (hx.const_add t)
    unfold dx
    apply (((ha.add (hb.add (he.const_mul (refl p)))).const_mul (decay t)).congr_deriv _).deriv
    ring
  · have ht := hasDerivAt_id' t
    have ha := (hf (t-4*X)).hasDerivAt.comp t (ht.sub_const (4*X))
    have hb := (hf (-t-4*X)).hasDerivAt.comp t (ht.neg.sub_const (4*X))
    have he := (hf (t+4*X)).hasDerivAt.comp t (ht.add_const (4*X))
    unfold dt
    apply ((hd.mul (ha.add (hb.add (he.const_mul (refl p))))).congr_deriv _).deriv
    simp only [Function.comp_apply,A,B]
    ring

theorem solid_rates (p : ℝ) {f : ℝ → ℝ} (hc : ContDiff ℝ 1 f) (t X : ℝ) :
    dx (vs p f) t X = -decay t * trans p * deriv f (t-X) ∧
    dt (vs p f) t X = trans p * (decay t * deriv f (t-X) - f (t-X)/2) := by
  have hf := ((contDiff_one_iff_deriv.mp hc).1 (t-X)).hasDerivAt
  have hd : HasDerivAt decay (-1/2) t := by
    apply (((hasDerivAt_id' t).div_const 2).const_sub 1).congr_deriv
    ring
  constructor
  · have hx := hf.comp X ((hasDerivAt_id' X).const_sub t)
    unfold dx
    apply ((hx.const_mul (decay t * trans p)).congr_deriv _).deriv
    ring
  · have ht := hf.comp t ((hasDerivAt_id' t).sub_const X)
    unfold dt
    apply (((hd.mul_const (trans p)).mul ht).congr_deriv _).deriv
    simp only [Function.comp_apply]
    ring

theorem initial_curl (p : ℝ) :
    dx (vf p unitPulse) 0 (-1/16) = -24 := by
  have h : HasDerivAt unitPulse 0 (-0.25) := by
    apply (hasDerivAt_const (-0.25 : ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show (-0.25:ℝ) < 0 by norm_num)] with x hx
    exact pulse_support x (Or.inl hx.le)
  rw [(water_rates p pulse_smooth 0 _).1]
  norm_num [decay]
  rw [show (1:ℝ)/4 = 0.25 by norm_num,pulse_slope.deriv,h.deriv]
  ring

theorem solid_response {p : ℝ} (hp : p ∈ Ioo 1 1.3) :
    dt (vs p unitPulse) 0.25 0 = trans p * (75/32) ∧
    0 < dt (vs p unitPulse) 0.25 0 ∧
    0 < vs p unitPulse 0.75 0.25 ∧
    dx (vs p unitPulse) 0.5 0.25 < 0 := by
  have he : dt (vs p unitPulse) 0.25 0 = trans p * (75/32) := by
    rw [(solid_rates p pulse_smooth _ _).2,sub_zero,pulse_slope.deriv]
    norm_num [unitPulse,decay]
  have h := (trans_range hp).1.1
  refine ⟨he,by rw [he]; positivity,?_,?_⟩
  · rw [vs,show (0.75:ℝ)-0.25 = 0.5 by norm_num,pulse_mid]
    norm_num [decay]
    positivity
  · rw [(solid_rates p pulse_smooth _ _).1,show (0.5:ℝ)-0.25 = 0.25 by norm_num,
      pulse_slope.deriv]
    unfold decay
    linarith

theorem attenuate {a b z e : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (h : |a-b| ≤ e) :
    |z*a-z*b| ≤ e := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hz.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans h

theorem grid_water_rates {p t : ℝ} {N : ℕ} (hp : p ∈ Ioo 1 1.3)
    (hn : 0 < N) (ht : t ∈ Icc (0:ℝ) 1) (X : ℝ) :
    |dx (vf p (interp N)) t X - dx (vf p unitPulse) t X| ≤ 96*(1/(N:ℝ))^3 ∧
    |dt (vf p (interp N)) t X - dt (vf p unitPulse) t X| ≤
      24*(1/(N:ℝ))^3 + 3/2*(1/(N:ℝ))^4 := by
  have hr := Ioo_subset_Icc_self (trans_range hp).2.1
  have hd : decay t ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [(decay_range ht).1.1],(decay_range ht).1.2⟩
  have ha := interp_gradient hn (t-4*X)
  have hb := interp_gradient hn (-t-4*X)
  have he := attenuate hr (interp_gradient hn (t+4*X))
  obtain ⟨hx,hs⟩ := water_rates p (interp_smooth N) t X
  obtain ⟨hy,hq⟩ := water_rates p pulse_smooth t X
  rw [hx,hy,hs,hq]
  constructor
  · rw [mul_assoc,mul_assoc,← mul_sub,abs_mul,abs_neg,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
    have he₁ := (abs_add_le _ _).trans (add_le_add ha hb)
    have he₂ := (abs_sub _ _).trans (add_le_add he₁ he)
    rw [← add_sub_add_comm,← sub_sub_sub_comm] at he₂
    exact (mul_le_mul_of_nonneg_left (attenuate hd he₂) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by ring)
  · rw [sub_sub_sub_comm,← sub_div]
    apply (abs_sub _ _).trans
    have he₁ := (abs_sub _ _).trans (add_le_add ha hb)
    have he₂ := (abs_add_le _ _).trans (add_le_add he₁ he)
    rw [← sub_sub_sub_comm,← add_sub_add_comm] at he₂
    have hv := (abs_add_le _ _).trans (add_le_add (interp_error hn (-t-4*X)).2
      (attenuate hr (interp_error hn (t+4*X)).2))
    have hv' := (abs_add_le _ _).trans (add_le_add (interp_error hn (t-4*X)).2 hv)
    rw [← add_sub_add_comm,← add_sub_add_comm] at hv'
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    unfold A B
    linarith only [attenuate hd he₂,hv']

theorem grid_solid_rates {p t : ℝ} {N : ℕ} (hp : p ∈ Ioo 1 1.3)
    (hn : 0 < N) (ht : t ∈ Icc (0:ℝ) 1) (X : ℝ) :
    |dx (vs p (interp N)) t X - dx (vs p unitPulse) t X| ≤ 4*(1/(N:ℝ))^3 ∧
    |dt (vs p (interp N)) t X - dt (vs p unitPulse) t X| ≤
      4*(1/(N:ℝ))^3 + 1/4*(1/(N:ℝ))^4 := by
  have hd : decay t ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [(decay_range ht).1.1],(decay_range ht).1.2⟩
  have ha := attenuate hd (interp_gradient hn (t-X))
  obtain ⟨hl,hu⟩ := (trans_range hp).1
  obtain ⟨hx,hs⟩ := solid_rates p (interp_smooth N) t X
  obtain ⟨hy,hq⟩ := solid_rates p pulse_smooth t X
  rw [hx,hy,hs,hq]
  constructor
  · simp only [neg_mul,mul_comm (decay t) (trans p),mul_assoc,neg_sub_neg,
      ← mul_sub,abs_mul,abs_of_pos hl,abs_of_nonneg hd.1,abs_sub_comm (deriv unitPulse _)]
    rw [← mul_sub,abs_mul,abs_of_nonneg hd.1] at ha
    exact (mul_le_mul hu.le ha (mul_nonneg hd.1 (abs_nonneg _)) (by norm_num)).trans_eq (by ring)
  · rw [← mul_sub,abs_mul,abs_of_pos hl,sub_sub_sub_comm,← sub_div]
    apply (mul_le_mul hu.le ((abs_sub _ _).trans (add_le_add ha le_rfl))
      (abs_nonneg _) (by norm_num)).trans
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith only [(interp_error hn (t-X)).2]

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.displacement_rate
#print axioms Kasumi.Antiplane.shift_layers
#print axioms Kasumi.Antiplane.position_rate
#print axioms Kasumi.Antiplane.position_injective
#print axioms Kasumi.Antiplane.moving_surface
#print axioms Kasumi.Antiplane.trace_shifts
#print axioms Kasumi.Antiplane.water_rates
#print axioms Kasumi.Antiplane.solid_rates
#print axioms Kasumi.Antiplane.initial_curl
#print axioms Kasumi.Antiplane.solid_response
#print axioms Kasumi.Antiplane.attenuate
#print axioms Kasumi.Antiplane.grid_water_rates
#print axioms Kasumi.Antiplane.grid_solid_rates
