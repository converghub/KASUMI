import free_geometry

/-! A local Eulerian representation of the initial velocity inherits
its three volume invariants. The full matrix must be spherical wherever
the initial gradient is spherical. The construction uses a local identity
in space and time, with no global inverse assumed. -/
noncomputable section
namespace Kasumi.FreeBoundary.Horizon
open Coupled Set Filter
open scoped Topology

variable {v u : Vec → Vec} {W : ℝ × Vec → Vec} {c t : ℝ} {x : Vec}

theorem placement_det (hv : ContDiff ℝ 1 v) (t : ℝ) (x : Vec) :
    (fderiv ℝ ((coast v).pos t) x).det = jac (eye + t • spatial v x) := by
  rw [Evolve.Solid.det_gradient]
  change jac ((coast v).F t x) = _
  rw [coast_gradient hv]

theorem chart_spectrum (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 1 u)
    (he : u ∘ (coast v).pos t =ᶠ[𝓝 x] v)
    (hp : 0 < dilation c t) (hs : Spectrum (spatial v x) c) :
    Spectrum (spatial u ((coast v).pos t x)) (rate c t) := by
  have hc (s : ℝ) :
      jac (eye + s • spatial u ((coast v).pos t x)) = dilation (rate c t) s ^ 3 := by
    have hf : (coast u).pos s ∘ (coast v).pos t =ᶠ[𝓝 x] (coast v).pos (t+s) := by
      filter_upwards [he] with a ha
      change (coast v).pos t a + s • u ((coast v).pos t a) = a + (t+s) • v a
      rw [show u ((coast v).pos t a) = v a from ha,add_smul]
      exact add_assoc _ _ _
    have H := hf.fderiv_eq (𝕜 := ℝ)
    have hv' : ContDiff ℝ 1 ((coast v).pos t) := contDiff_id.add (hv.const_smul t)
    have hu' : ContDiff ℝ 1 ((coast u).pos s) := contDiff_id.add (hu.const_smul s)
    rw [fderiv_comp x (hu'.differentiable le_rfl _) (hv'.differentiable le_rfl _)] at H
    have hm (f g : Vec →L[ℝ] Vec) : (f.comp g).det = f.det * g.det :=
      LinearMap.det_comp f.toLinearMap g.toLinearMap
    have hD := congrArg (fun g : Vec →L[ℝ] Vec => g.det) H
    dsimp only at hD
    rw [hm,placement_det hu,placement_det hv,placement_det hv,
      spectrum_jac hs,spectrum_jac hs] at hD
    apply mul_right_cancel₀ (pow_ne_zero 3 hp.ne')
    rw [hD,← mul_pow]
    congr 1
    unfold rate
    change 1+c*(t+s) = (1+c / dilation c t*s)*dilation c t
    have hz : dilation c t ≠ 0 := hp.ne'
    field_simp
    unfold dilation
    ring
  exact spectrum_three (T := 1) zero_lt_one (hc _) (hc _) (hc _)

theorem chart_spherical (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 1 u)
    (he : u ∘ (coast v).pos t =ᶠ[𝓝 x] v)
    (hp : 0 < dilation c t) (hs : spatial v x = c • eye) :
    spatial u ((coast v).pos t x) = rate c t • eye := by
  have hF : ContDiff ℝ 1 ((coast v).pos t) := contDiff_id.add (hv.const_smul t)
  have H := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hu.differentiable le_rfl _) (hF.differentiable le_rfl _)] at H
  funext i j
  have e : fderiv ℝ ((coast v).pos t) x (Pi.single j 1) = dilation c t • (Pi.single j 1 : Vec) := by
    funext k
    change (coast v).F t x k j = _
    rw [coast_gradient hv,hs]
    simp [dilation,eye,Pi.single_apply,eq_comm (a := j)]
    split <;> ring
  have h := congrArg (fun g : Vec →L[ℝ] Vec => g (Pi.single j 1) i) H
  dsimp only [ContinuousLinearMap.comp_apply] at h
  rw [e,map_smul,Pi.smul_apply,smul_eq_mul] at h
  change dilation c t * spatial u ((coast v).pos t x) i j = spatial v x i j at h
  rw [hs,Pi.smul_apply,Pi.smul_apply,smul_eq_mul] at h
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,rate,div_mul_eq_mul_div]
  exact (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans h)

theorem material_const (hw : ContDiff ℝ 1 W)
    (h : ∀ᶠ q : ℝ × Vec in 𝓝 (t,x), W (q.1,(coast v).pos q.1 q.2) = v q.2) :
    let y := (coast v).pos t x
    fderiv ℝ W (t,y) (1,W (t,y)) = 0 := by
  have he : (fun s => W (s,(coast v).pos s x)) =ᶠ[𝓝 t] fun _ => v x :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually h
  have hp : HasDerivAt (fun s => (coast v).pos s x) (v x) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (v x)).const_add x)
  have hx := (hw.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt
    (f := fun s => (s,(coast v).pos s x)) t ((hasDerivAt_id' t).prodMk hp)
  dsimp only
  rw [show W (t,(coast v).pos t x) = v x from he.eq_of_nhds]
  exact hx.unique ((hasDerivAt_const t (v x)).congr_of_eventuallyEq he)

theorem field_laws (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 W)
    (h : ∀ᶠ q : ℝ × Vec in 𝓝 (t,x), W (q.1,(coast v).pos q.1 q.2) = v q.2)
    (hp : 0 < dilation c t) (hs : Spectrum (spatial v x) c) :
    let y := (coast v).pos t x
    let A := spatial (fun z => W (t,z)) y
    trace A = 3*rate c t ∧ (spatial v x = c • eye → A = rate c t • eye) ∧
      fderiv ℝ W (t,y) (1,W (t,y)) = 0 := by
  let u := fun z => W (t,z)
  have hu : ContDiff ℝ 1 u := hw.comp (contDiff_const.prodMk contDiff_id)
  have he : u ∘ (coast v).pos t =ᶠ[𝓝 x] v :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually h
  exact ⟨(chart_spectrum hv hu he hp hs).1,chart_spherical hv hu he hp,material_const hw h⟩

end Kasumi.FreeBoundary.Horizon
end
#print axioms Kasumi.FreeBoundary.Horizon.placement_det
#print axioms Kasumi.FreeBoundary.Horizon.chart_spectrum
#print axioms Kasumi.FreeBoundary.Horizon.chart_spherical
#print axioms Kasumi.FreeBoundary.Horizon.material_const
#print axioms Kasumi.FreeBoundary.Horizon.field_laws
