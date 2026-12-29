import ImpactTwinVelocity

/-! On the unique ray of equal normal velocities the two sound speeds
also coincide. The isentropic formula then puts the larger density in
the larger-exponent gas. This reverses the order at the contact. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set Real

variable {o : Shot} {a b : Fluid} {S T : Stack} {s : ℝ}

def logLoss (g x : ℝ) := -(2/g) * log (1+g*x)

theorem loss_deriv {g x : ℝ} (hg : 0 < g) (hx : 0 ≤ x) :
    HasDerivAt (logLoss g) (-(2/(1+g*x))) x := by
  have hp : 0 < 1+g*x := by positivity
  apply (((((hasDerivAt_id' x).const_mul g).const_add 1).log hp.ne').const_mul
    (-(2/g))).congr_deriv
  field_simp
  ring

theorem loss_strict {g k x : ℝ} (hg : 0 < g) (hk : g < k) (hx : 0 < x) :
    logLoss g x < logLoss k x := by
  have hp := hg.trans hk
  have hu (t : ℝ) (ht : t ∈ Ioo 0 x) : 0 < -(2/(1+k*t)) - -(2/(1+g*t)) :=
    sub_pos.mpr (neg_lt_neg (div_lt_div_of_pos_left zero_lt_two
      (add_pos zero_lt_one (mul_pos hg ht.1))
      (add_lt_add_left (mul_lt_mul_of_pos_right hk ht.1) _)))
  have h := inc hx (fun _ ht => (loss_deriv hp ht.1).sub (loss_deriv hg ht.1)) hu
  rw [show logLoss k 0 = 0 by simp [logLoss],show logLoss g 0 = 0 by simp [logLoss],
    sub_zero,sub_pos] at h
  exact h

theorem sound_quotient (hc : 0 < lineSound S s) :
    S.gas.post.c / lineSound S s =
      1 + (S.gas.post.g.γ - 1) * ((lineVelocity S s - S.gas.v) / (2 * lineSound S s)) := by
  have h := Fan.invariant S.gas.post S.gas.v s
  have hg := sub_pos.mpr S.gas.post.g.exponent
  change lineVelocity S s + 2*lineSound S s/(S.gas.post.g.γ-1) = _ at h
  field_simp at h ⊢
  linear_combination -(lineSound S s) * h

theorem line_log (hc : 0 < lineSound S s) :
    log (lineDensity S s) = log S.gas.post.ρ +
      logLoss (S.gas.post.g.γ - 1) ((lineVelocity S s - S.gas.v) / (2 * lineSound S s)) := by
  have h := Fan.ratio_pos S.gas.post S.gas.v hc
  rw [logLoss,←sound_quotient hc,lineDensity,Fan.rho,
    Real.log_mul S.gas.post.density.ne' (Real.rpow_pos_of_pos h _).ne',
    Real.log_rpow h,Fan.ratio,←inv_div S.gas.post.c (Fan.C S.gas.post S.gas.v s),
    Real.log_inv]
  change _ + _ * -log (S.gas.post.c / lineSound S s) = _
  ring

namespace Twin

variable (p : Twin o a b S T)
include p

theorem velocity_large : velocityRay S T ∈ Ioo (firstRay T) (lastRay T) :=
  ⟨p.heads.trans p.velocity_inner.1,p.velocity_inner.2.trans p.tips⟩

theorem sound_meets : lineSound S (velocityRay S T) = lineSound T (velocityRay S T) := by
  have h := p.velocity_meets
  rw [lineVelocity,lineVelocity,Fan.v,Fan.v,add_right_inj] at h
  exact h

theorem mass_reversal :
    lineDensity S (velocityRay S T) < lineDensity T (velocityRay S T) := by
  have hc := ray_sound p.released.1 p.velocity_inner.2.le
  have hd := ray_sound p.released.2 p.velocity_large.2.le
  have hv := line_strict T p.velocity_large.1
  rw [(line_start p.released.2).1] at hv
  have hp : 0 < lineDensity S (velocityRay S T) := Fan.rho_pos _ _ hc
  have hq : 0 < lineDensity T (velocityRay S T) := Fan.rho_pos _ _ hd
  rw [←Real.log_lt_log_iff hp hq,line_log hc,line_log hd,p.velocity_meets,p.gas_speed,p.gas_density,p.sound_meets,
    add_lt_add_iff_left]
  exact loss_strict (sub_pos.mpr S.gas.post.g.exponent)
    (sub_lt_sub_right p.gas_exponent _) (div_pos (sub_pos.mpr hv) (mul_pos zero_lt_two hd))

theorem density_at_meeting :
    massDensity S (velocityRay S T) < massDensity T (velocityRay S T) := by
  rw [massDensity,massDensity,ray_inner (Ioo_subset_Icc_self p.velocity_inner),
    ray_inner (Ioo_subset_Icc_self p.velocity_large)]
  exact p.mass_reversal

theorem velocity_density (hs : s ∈ Ioo (firstRay T) (lastRay T)) :
    normal S s ≠ normal T s ∨ massDensity S s < massDensity T s := by
  rcases eq_or_ne s (velocityRay S T) with rfl|h
  · exact .inr p.density_at_meeting
  exact .inl (mt (p.normal_split hs).2.1.mp h)

end Twin

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.loss_deriv
#print axioms Kasumi.Impact.Echo.loss_strict
#print axioms Kasumi.Impact.Echo.sound_quotient
#print axioms Kasumi.Impact.Echo.line_log
#print axioms Kasumi.Impact.Echo.Twin.velocity_large
#print axioms Kasumi.Impact.Echo.Twin.sound_meets
#print axioms Kasumi.Impact.Echo.Twin.mass_reversal
#print axioms Kasumi.Impact.Echo.Twin.density_at_meeting
#print axioms Kasumi.Impact.Echo.Twin.velocity_density
