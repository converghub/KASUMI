import ImpactFanShearMotion

/-! A sheared fan solves all the coupled bulk equations. Material
vorticity per unit density depends only on the incoming profile. -/
noncomputable section
namespace Kasumi.Impact.Fan.Shear
open Coupled Finset

variable (a : Fluid) (u : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
  (x t : ℝ) {z : X}

include hf

theorem advected (ht : t < z 0) (hc : 0 < C a u (xi x t z))
    {g : Scalar} (hg : DifferentiableAt ℝ g z) :
    divergence (fun k y => mass (body a u f x t) k y * g y) z =
      ∑ k, mass (body a u f x t) k z * dx k g z := by
  have h := regular a u f hf x t ht hc
  rw [divergence]
  simp only [fun k => Chart.product (h.m k) hg k,sum_add_distrib,←mul_sum]
  change _ + g z * divergence (mass (body a u f x t)) z = _
  rw [continuity a u f hf x t ht hc,mul_zero,add_zero]

theorem acceleration (ht : t < z 0) (hc : 0 < C a u (xi x t z)) (i : Axis) :
    (∑ k, mass (body a u f x t) k z * dx k (fun y => (body a u f x t).v y i) z) =
      divergence (traction (body a u f x t) i) z := by
  rw [traction_eq,Fan.traction_div a u 0 x t ht hc]
  fin_cases i
  · exact contraction a u f x t ht (v_deriv a u _)
  · simp +decide [dx,body,axial]
  · exact carried a u f x t ht hc (hf.differentiable (by norm_num) (label a u x t z))

theorem impulse (ht : t < z 0) (hc : 0 < C a u (xi x t z)) (i : Axis) :
    divergence (momentum (body a u f x t) i) z = 0 := by
  let b := body a u f x t
  have h := regular a u f hf x t ht hc
  have htr (k : Slot) : DifferentiableAt ℝ (traction b i k) z := by
    have he : traction b i k = fun y => mass b k y * b.v y i - momentum b i k y := by
      funext y
      simp only [momentum,sub_sub_cancel]
    rw [he]
    exact ((h.m k).mul (h.velocity i)).sub (h.p i k)
  have hd (k : Slot) : dx k (momentum b i k) z =
      dx k (fun y => mass b k y * b.v y i) z - dx k (traction b i k) z :=
    (along (h.p i k) k).unique
      ((along ((h.m k).mul (h.velocity i)) k).sub (along (htr k) k))
  change divergence (momentum b i) z = 0
  rw [divergence]
  simp only [hd,sum_sub_distrib]
  change divergence (fun k y => mass b k y * b.v y i) z - divergence (traction b i) z = 0
  rw [advected a u f hf x t ht hc (h.velocity i),acceleration a u f hf x t ht hc,sub_self]

theorem thermal_work (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    divergence (thermal (body a u f x t)) z = reversible (body a u f x t) z := by
  have h : thermal (body a u f x t) =
      fun k y => mass (body a u f x t) k y * e a u (xi x t y) := by
    funext k y
    cases k using Fin.cases <;> simp [thermal,body,Fan.body]
  have hd : DifferentiableAt ℝ (fun y => e a u (xi x t y)) z :=
    (e_deriv a u hc).differentiableAt.comp z ((xi_smooth x t ht).differentiableAt le_rfl)
  rw [h,advected a u f hf x t ht hc hd,contraction a u f x t ht (e_deriv a u hc),
    work a u f hf x t ht hc,mul_div_cancel₀ _ (mul_pos (rho_pos a u hc) hc).ne',mul_div_assoc]
  rfl

theorem equations (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    Equations (body a u f x t) z 0 0 := by
  have h := regular a u f hf x t ht hc
  refine ⟨h,rho_pos a u hc,le_rfl,le_rfl,continuity a u f hf x t ht hc,?_,?_,
    kinematics a u f hf x t ht hc⟩
  · intro i
    simp [impulse a u f hf x t ht hc]
  · have hP : (body a u f x t).P = fun _ _ _ => 0 := rfl
    rw [Coupled.transport h,stress_power]
    simp [thermal_work a u f hf x t ht hc,continuity a u f hf x t ht hc,
      impulse a u f hf x t ht hc,viscosity_zero,hP,contract]

theorem entropy_balance (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    divergence (fun k y => mass (body a u f x t) k y *
      (a.g.cv * (Real.log (P a u (xi x t y)) - a.g.γ * Real.log (rho a u (xi x t y))))) z = 0 := by
  have h : HasDerivAt (fun s => a.g.cv * (Real.log (P a u s) - a.g.γ * Real.log (rho a u s)))
      0 (xi x t z) := by
    apply (hasDerivAt_const (xi x t z) (a.g.cv *
      (Real.log a.P - a.g.γ * Real.log a.ρ))).congr_of_eventuallyEq
    exact ((C_deriv a u (xi x t z)).continuousAt.eventually (eventually_gt_nhds hc)).mono
      fun _ hy => congrArg (a.g.cv * ·) (isentropic a u hy)
  have hs : DifferentiableAt ℝ (fun y => a.g.cv * (Real.log (P a u (xi x t y)) -
      a.g.γ * Real.log (rho a u (xi x t y)))) z :=
    h.differentiableAt.comp z ((xi_smooth x t ht).differentiableAt le_rfl)
  rw [advected a u f hf x t ht hc hs,contraction a u f x t ht h,mul_zero,zero_div]

theorem specific_curl (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    Pulse.curl₂ (body a u f x t) z / (body a u f x t).ρ z =
      -deriv f (label a u x t z) / a.ρ := by
  rw [curl a u f hf x t ht hc]
  change _ / rho a u (xi x t z) = _
  rw [div_eq_iff (rho_pos a u hc).ne']
  ring

open Filter Topology

/-- Conservation of the vorticity current, including the physical density
in the material derivative and the density ratio in the shear gradient. -/
theorem curl_transport (ht : t < z 0) (hc : 0 < C a u (xi x t z)) :
    divergence (fun k y => mass (body a u f x t) k y *
      (Pulse.curl₂ (body a u f x t) y / (body a u f x t).ρ y)) z = 0 := by
  let b := body a u f x t
  let g := fun s => -deriv f s / a.ρ
  have h' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2
  have hd : DifferentiableAt ℝ g (label a u x t z) :=
    (h'.differentiable le_rfl _).neg.div_const a.ρ
  have hg : DifferentiableAt ℝ (fun y => g (label a u x t y)) z :=
    hd.comp z ((label_smooth a u x t ht hc).differentiableAt le_rfl)
  have he : ∀ᶠ y : X in 𝓝 z, t < y 0 :=
    continuousAt_const.eventually_lt (continuous_apply 0).continuousAt ht
  have hp : ∀ᶠ y : X in 𝓝 z, 0 < C a u (xi x t y) :=
    ((C_deriv a u _).continuousAt.comp (xi_smooth x t ht).continuousAt).eventually
      (eventually_gt_nhds hc)
  have heq (k : Slot) :
      (fun y => mass b k y * (Pulse.curl₂ b y / b.ρ y)) =ᶠ[𝓝 z]
      (fun y => mass b k y * g (label a u x t y)) :=
    (he.and hp).mono fun _ h => congrArg (_ * ·) (specific_curl a u f hf x t h.1 h.2)
  calc
    _ = divergence (fun k y => mass b k y * g (label a u x t y)) z := by
      apply sum_congr rfl
      intro k _
      exact congrArg (fun L : X →L[ℝ] ℝ => L (basis k)) (heq k).fderiv_eq
    _ = 0 := by rw [advected a u f hf x t ht hc hg,carried a u f x t ht hc hd]

theorem head_curl (ht : t < z 0) (hz : xi x t z = head a u) :
    Pulse.curl₂ (body a u f x t) z = -deriv f (z 1 - x - u * (z 0 - t)) := by
  have hc : 0 < C a u (xi x t z) := by rw [hz,(head_values a u).1]; exact a.c_pos
  rw [curl a u f hf x t ht hc,head_label a u x t ht hz,hz,(head_values a u).2.2.1,
    div_self a.density.ne',one_mul]

theorem tail_curl {d : ℝ} (hd : -a.P < d) (ht : t < z 0) (hz : xi x t z = tail a u d) :
    Pulse.curl₂ (body a u f x t) z = rhoStar a d / a.ρ *
      (-deriv f ((rhoStar a d / a.ρ) * (z 1 - x - uStar a u d * (z 0 - t)))) := by
  rw [curl a u f hf x t ht (C_pos a u hd hz.le),tail_label a u x t hd ht hz,hz,
    (tail_values a u hd).2.1]

/-- Compare two events on the same material label. Every nonzero
incoming vorticity is strictly attenuated by a finite expansion. -/
theorem attenuation {d : ℝ} (hd : -a.P < d) (hn : d < 0) {y : X}
    (hy : t < y 0) (hz : t < z 0) (hh : xi x t y = head a u) (ht : xi x t z = tail a u d)
    (he : label a u x t y = label a u x t z) :
    let b := body a u f x t
    Pulse.curl₂ b z = rhoStar a d / a.ρ * Pulse.curl₂ b y ∧
      (Pulse.curl₂ b y ≠ 0 → |Pulse.curl₂ b z| < |Pulse.curl₂ b y|) := by
  intro b
  have hc : 0 < C a u (xi x t y) := by rw [hh,(head_values a u).1]; exact a.c_pos
  have h : Pulse.curl₂ b z = rhoStar a d / a.ρ * Pulse.curl₂ b y := by
    unfold b
    rw [curl a u f hf x t hz (C_pos a u hd ht.le),curl a u f hf x t hy hc,hh,ht,he,
      (head_values a u).2.2.1,(tail_values a u hd).2.1,div_self a.density.ne',one_mul]
  refine ⟨h,fun hv => ?_⟩
  rw [h,abs_mul,abs_of_pos (div_pos (rhoStar_pos a hd) a.density)]
  exact mul_lt_of_lt_one_left (abs_pos.mpr hv)
    ((div_lt_one a.density).mpr (expansion a u hd hn).2.1)

end Kasumi.Impact.Fan.Shear
#print axioms Kasumi.Impact.Fan.Shear.advected
#print axioms Kasumi.Impact.Fan.Shear.acceleration
#print axioms Kasumi.Impact.Fan.Shear.impulse
#print axioms Kasumi.Impact.Fan.Shear.thermal_work
#print axioms Kasumi.Impact.Fan.Shear.equations
#print axioms Kasumi.Impact.Fan.Shear.entropy_balance
#print axioms Kasumi.Impact.Fan.Shear.specific_curl
#print axioms Kasumi.Impact.Fan.Shear.curl_transport
#print axioms Kasumi.Impact.Fan.Shear.head_curl
#print axioms Kasumi.Impact.Fan.Shear.tail_curl
#print axioms Kasumi.Impact.Fan.Shear.attenuation
