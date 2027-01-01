import free_balance
import free_map
import Mathlib.Algebra.QuadraticDiscriminant

/-! Material acceleration extracted from the original continuum momentum
equation. The inertial transport term is cancelled by differentiating the
same spatial probe on particle paths. Statements are local in time. -/
noncomputable section
namespace Kasumi.FreeBoundary.Motion
open Coupled hiding elastic
open Set MeasureTheory Filter

structure Accelerating (m : Motion) (b : Body) (a : ℝ → Vec → Vec) (t : ℝ) : Prop where
  pos : Continuous (fun p : ℝ × Vec => m.pos p.1 p.2)
  vel : Continuous (fun p : ℝ × Vec => m.vel p.1 p.2)
  acc : Continuous (fun p : ℝ × Vec => a p.1 p.2)
  local_rates : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ b.region, ∀ s ∈ Metric.ball t r,
    HasDerivAt (fun u => m.pos u x) (m.vel s x) s ∧
    HasDerivAt (fun u => m.vel u x) (a s x) s

variable {m : Motion} {b : Body} {a : ℝ → Vec → Vec} {t c : ℝ}

theorem pair_continuity {E : Type*} [TopologicalSpace E] {f g : E → Vec}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => pair (f x) (g x)) :=
  continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hg)

theorem probe_rate (h : Accelerating m b a t) {f : Vec → Vec} (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun s => ∫ x, pair (m.vel s x) (f (m.pos s x)) ∂b.mass)
      ((∫ x, pair (a t x) (f (m.pos t x)) ∂b.mass) +
        ∫ x, m.transport f t x ∂b.mass) t := by
  obtain ⟨r,hr,hx⟩ := h.local_rates
  let F := fun s x => pair (m.vel s x) (f (m.pos s x))
  let A := fun s x => pair (a s x) (f (m.pos s x))
  let D := fun s x => A s x + m.transport f s x
  have hF : Continuous (fun p : ℝ × Vec => F p.1 p.2) :=
    pair_continuity h.vel (hf.continuous.comp h.pos)
  have hA : Continuous (fun p : ℝ × Vec => A p.1 p.2) :=
    pair_continuity h.acc (hf.continuous.comp h.pos)
  have hB : Continuous (fun p : ℝ × Vec => m.transport f p.1 p.2) :=
    pair_continuity h.vel (((hf.continuous_fderiv le_rfl).comp h.pos).clm_apply h.vel)
  have hD : Continuous (fun p : ℝ × Vec => D p.1 p.2) := hA.add hB
  have hc {g : ℝ → Vec → ℝ} (hg : Continuous (fun p : ℝ × Vec => g p.1 p.2)) (s : ℝ) :
      Continuous (g s) := hg.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (A t) b.mass :=
    on_compact_integrable b.compact b.mass_inside (hc hA t)
  have hj : Integrable (m.transport f t) b.mass :=
    on_compact_integrable b.compact b.mass_inside (hc hB t)
  change HasDerivAt (fun s => ∫ x, F s x ∂b.mass)
    ((∫ x, A t x ∂b.mass) + ∫ x, m.transport f t x ∂b.mass) t
  rw [← integral_add hi hj]
  obtain ⟨M,hM⟩ := ((isCompact_closedBall t r).prod b.compact).exists_bound_of_continuousOn
    hD.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (x₀ := t) (ε := r) hr
    (Eventually.of_forall fun s => (hc hF s).aestronglyMeasurable)
    (on_compact_integrable b.compact b.mass_inside (hc hF t))
    (hc hD t).aestronglyMeasurable ?_ (integrable_const M) ?_).2
  · exact b.mass_inside.mono fun x hy s hs => hM (s,x) ⟨Metric.ball_subset_closedBall hs,hy⟩
  · filter_upwards [b.mass_inside] with x hy
    intro s hs
    obtain ⟨hp,hv⟩ := hx x hy s hs
    have hd := (hf.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s hp
    have hvf := HasDerivAt.sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.mp hv i).mul (hasDerivAt_pi.mp hd i)
    simpa only [F,D,A,transport,pair,Function.comp_apply,Finset.sum_add_distrib] using hvf

theorem acceleration_test (h : Accelerating m b a t) (hm : m.Momentum b c t)
    {f : Vec → Vec} (hf : ContDiff ℝ 1 f) :
    (∫ x, pair (a t x) (f (m.pos t x)) ∂b.mass) =
      -(∫ x, m.tension f t x ∂b.shear) + ∫ x, m.traction b c f t x ∂b.vol := by
  linarith only [(probe_rate h hf).unique (hm f hf).2.2]

theorem acceleration_moment (h : Accelerating m b a t) (hr : m.Regular b c t)
    (hm : m.Momentum b c t) :
    (∫ x, pair (a t x) (m.pos t x) ∂b.mass) =
      -4 * m.stored b t + 3 * m.internal b t - 3 * m.load b c t := by
  have he := acceleration_test h hm (f := id) contDiff_id
  simp only [id_eq,tension_id,traction_id,integral_const_mul,integral_sub hr.compress hr.outside] at he
  rw [he,stored,internal,load]
  ring

theorem inward_acceleration (h : Accelerating m b a t) (hr : m.Regular b c t)
    (hm : m.Momentum b c t) (hp : m.internal b t = m.load b c t) (hs : 0 < m.stored b t) :
    ∃ x ∈ b.region, pair (a t x) (m.pos t x) < 0 := by
  by_contra! hn
  have he : 0 ≤ ∫ x, pair (a t x) (m.pos t x) ∂b.mass :=
    integral_nonneg_of_ae (b.mass_inside.mono hn)
  linarith only [he,acceleration_moment h hr hm,hp,hs]

theorem jacobian_pressure (hp : 0 < dilation c t)
    (hj : ∀ᵐ x ∂b.vol, m.J t x = dilation c t ^ 3) : m.internal b t = m.load b c t := by
  apply integral_congr_ae
  filter_upwards [hj] with x hx
  rw [compression,ambient,exterior,hx]
  field_simp
  ring

/-- The squared norm inequality is valid also for a probe of zero mass norm. -/
theorem probe_lower_bound (h : Accelerating m b a t) {f : Vec → Vec} (hf : Continuous f) :
    (∫ x, pair (a t x) (f (m.pos t x)) ∂b.mass)^2 ≤
      4 * (∫ x, sq (f (m.pos t x)) ∂b.mass) * ∫ x, sq (a t x) ∂b.mass := by
  have hv : Continuous (a t) := h.acc.comp (continuous_const.prodMk continuous_id)
  have hx : Continuous (fun x => f (m.pos t x)) :=
    hf.comp (h.pos.comp (continuous_const.prodMk continuous_id))
  have hk : Integrable (fun x => sq (a t x)) b.mass :=
    on_compact_integrable b.compact b.mass_inside (sq_c1.continuous.comp hv)
  have hi : Integrable (fun x => sq (f (m.pos t x))) b.mass :=
    on_compact_integrable b.compact b.mass_inside (sq_c1.continuous.comp hx)
  have hm := on_compact_integrable b.compact b.mass_inside (pair_continuity hv hx)
  have he (r : ℝ) : 0 ≤ (∫ x, sq (f (m.pos t x)) ∂b.mass) * (r*r) +
      -(∫ x, pair (a t x) (f (m.pos t x)) ∂b.mass) * r + ∫ x, sq (a t x) ∂b.mass := by
    have hs : Integrable (fun x => sq (a t x) - r * pair (a t x) (f (m.pos t x))) b.mass :=
      hk.sub (hm.const_mul _)
    have hn : 0 ≤ ∫ x, sq (a t x - r • f (m.pos t x)) ∂b.mass :=
      integral_nonneg fun x => sq_pos _
    simp only [sq_shift,integral_add hs (hi.const_mul (r ^ 2)),
      integral_sub hk (hm.const_mul _),integral_const_mul] at hn
    linarith only [hn]
  simpa only [discrim,neg_sq,sub_nonpos] using discrim_le_zero he

/-- A nonzero simple shear costs energy even when its signed mean vanishes.
This divergence-free probe extracts its action without any restriction on
the pressure field. -/
theorem shear_probe_work {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (y : Vec) :
    let s := deriv g (y 1)
    work (simpleShear s) (spatial (Drift.cross g) y) = 2*s^2 + 4*s^4/3 := by
  simp [work,shearStress,Coupled.elastic,piola,stretch,contract,simpleShear,shearStrain,
    deviator,gram,trace,eye,Fin.sum_univ_three,Drift.cross_gradient hg]
  ring

theorem simple_shear_response (h : Accelerating m b a t) (hm : m.Momentum b c t)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : ∀ᵐ x ∂b.shear, m.F t x = simpleShear (deriv g (m.pos t x 1))) :
    (∫ x, a t x 0 * g (m.pos t x 1) ∂b.mass) =
      -(∫ x, 2*(deriv g (m.pos t x 1))^2 + 4*(deriv g (m.pos t x 1))^4/3 ∂b.shear) := by
  have ht : m.traction b c (Drift.cross g) t = fun _ => 0 := by
    funext x
    simp [traction,trace,Fin.sum_univ_three,Drift.cross_gradient hg]
  have he := acceleration_test h hm (Drift.cross_smooth hg)
  rw [ht,integral_zero,add_zero] at he
  have hp (x) : pair (a t x) (Drift.cross g (m.pos t x)) =
      a t x 0 * g (m.pos t x 1) := by
    simp [pair,Fin.sum_univ_three,Drift.cross,Pi.single_apply]
  simp only [hp] at he
  rw [he]
  congr 1
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [tension,hx]
  exact shear_probe_work hg _

theorem shear_forces_acceleration (h : Accelerating m b a t) (hm : m.Momentum b c t)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : ∀ᵐ x ∂b.shear, m.F t x = simpleShear (deriv g (m.pos t x 1)))
    (hne : ¬ ∀ᵐ x ∂b.shear, deriv g (m.pos t x 1) = 0) :
    ∃ x ∈ b.region, a t x 0 * g (m.pos t x 1) < 0 := by
  let G := fun x => 2*(deriv g (m.pos t x 1))^2 + 4*(deriv g (m.pos t x 1))^4/3
  have hi : Integrable G b.shear := by
    apply (hm _ (Drift.cross_smooth hg)).1.congr
    filter_upwards [hs] with x hx
    rw [tension,hx]
    exact shear_probe_work hg _
  have hn (x) : 0 ≤ G x := by unfold G; positivity
  by_contra! hh
  have ha : 0 ≤ ∫ x, a t x 0 * g (m.pos t x 1) ∂b.mass :=
    integral_nonneg_of_ae (b.mass_inside.mono hh)
  rw [simple_shear_response h hm hg hs] at ha
  have he := (integral_eq_zero_iff_of_nonneg hn hi).mp
    (le_antisymm (neg_nonneg.mp ha) (integral_nonneg hn))
  apply hne
  filter_upwards [he] with x hx
  change G x = 0 at hx
  unfold G at hx
  by_contra hne'
  have hp : 0 < 2*(deriv g (m.pos t x 1))^2 + 4*(deriv g (m.pos t x 1))^4/3 := by
    have := sq_pos_of_ne_zero hne'
    positivity
  exact hp.ne' hx

/-- A strictly positive squared impulse gives a computable constraint on
the mass-weighted acceleration norm, independent of pressure. -/
theorem shear_acceleration_bound (h : Accelerating m b a t) (hm : m.Momentum b c t)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : ∀ᵐ x ∂b.shear, m.F t x = simpleShear (deriv g (m.pos t x 1))) :
    (∫ x, 2*(deriv g (m.pos t x 1))^2 + 4*(deriv g (m.pos t x 1))^4/3 ∂b.shear)^2 ≤
      (∫ x, (g (m.pos t x 1))^2 ∂b.mass) * ∫ x, pair (a t x) (a t x) ∂b.mass := by
  have hl := probe_lower_bound h (Drift.cross_smooth hg).continuous
  have hp (x) : pair (a t x) (Drift.cross g (m.pos t x)) =
      a t x 0 * g (m.pos t x 1) := by
    simp [pair,Fin.sum_univ_three,Drift.cross,Pi.single_apply]
  have hf (x) : sq (Drift.cross g (m.pos t x)) = (g (m.pos t x 1))^2 / 2 := by
    simp [sq,pair,Fin.sum_univ_three,Drift.cross,Pi.single_apply,pow_two]
  simp only [hp,hf,simple_shear_response h hm hg hs,neg_sq] at hl
  unfold sq at hl
  rw [integral_div,integral_div] at hl
  linarith only [hl]

/-- Choose S as a fluid phase or any selected neighbourhood of an
interface. A nonzero stress projection with a spatial probe vanishing
outside S forces a positive mass of accelerating labels in S. -/
theorem local_acceleration (h : Accelerating m b a t) (hm : m.Momentum b c t)
    {f : Vec → Vec} (hf : ContDiff ℝ 1 f) {S : Set Vec}
    (hs : ∀ x ∈ b.region, x ∉ S → f (m.pos t x) = 0)
    (hn : (∫ x, m.tension f t x ∂b.shear) ≠ ∫ x, m.traction b c f t x ∂b.vol) :
    0 < b.mass {x | x ∈ S ∧ a t x ≠ 0} := by
  by_contra! hz
  have he : ∀ᵐ x ∂b.mass, ¬(x ∈ S ∧ a t x ≠ 0) := by
    rw [ae_iff]
    simpa only [not_not] using nonpos_iff_eq_zero.mp hz
  have hv : (fun x => pair (a t x) (f (m.pos t x))) =ᵐ[b.mass] (fun _ => 0) := by
    filter_upwards [he,b.mass_inside] with x hx hk
    by_cases hi : x ∈ S
    · have ha : a t x = 0 := by by_contra ha; exact hx ⟨hi,ha⟩
      simp [ha,pair]
    · simp [hs x hk hi,pair]
  have ha := acceleration_test h hm hf
  rw [integral_congr_ae hv,integral_zero] at ha
  exact hn (by linarith only [ha])

end Kasumi.FreeBoundary.Motion
end

#print axioms Kasumi.FreeBoundary.Motion.pair_continuity
#print axioms Kasumi.FreeBoundary.Motion.probe_rate
#print axioms Kasumi.FreeBoundary.Motion.acceleration_test
#print axioms Kasumi.FreeBoundary.Motion.acceleration_moment
#print axioms Kasumi.FreeBoundary.Motion.inward_acceleration
#print axioms Kasumi.FreeBoundary.Motion.jacobian_pressure
#print axioms Kasumi.FreeBoundary.Motion.probe_lower_bound
#print axioms Kasumi.FreeBoundary.Motion.shear_probe_work
#print axioms Kasumi.FreeBoundary.Motion.simple_shear_response
#print axioms Kasumi.FreeBoundary.Motion.shear_forces_acceleration
#print axioms Kasumi.FreeBoundary.Motion.shear_acceleration_bound
#print axioms Kasumi.FreeBoundary.Motion.local_acceleration
