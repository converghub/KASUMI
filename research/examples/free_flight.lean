import free_profile

/-! Construction from the initial drift. Deviatoric stress vanishes
almost everywhere for the solid shear measure. The Jacobian is spatially constant even on
the fluid labels where the deformation need not be a similarity. -/
noncomputable section
namespace Kasumi.FreeBoundary.Drift
open Coupled hiding elastic
open Set MeasureTheory Filter
open scoped Topology

variable (b : Body) {v : Vec → Vec}

/-- Differentiate an arbitrary scalar test on straight paths with
continuous, possibly nonuniform, launch velocities. -/
theorem line_scalar (hv : Continuous v) (t : ℝ) {f : Vec → ℝ} (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun s : ℝ => ∫ x, f (x + s • v x) ∂b.mass)
      (∫ x, fderiv ℝ f (x + t • v x) (v x) ∂b.mass) t := by
  have hmap : Continuous (fun p : ℝ × Vec => p.2 + p.1 • v p.2) :=
    continuous_snd.add (continuous_fst.smul (hv.comp continuous_snd))
  refine compact_rate b.compact b.mass_inside t
    (F := fun s x => f (x + s • v x)) (D := fun s x => fderiv ℝ f (x + s • v x) (v x))
    (fun _ => hf.continuous.comp (continuous_id.add (hv.const_smul _)))
    (((hf.continuous_fderiv le_rfl).comp hmap).clm_apply (hv.comp continuous_snd)) ?_
  intro x s
  have hd : HasDerivAt (fun u : ℝ => x + u • v x) (v x) s := by
    simpa using (((hasDerivAt_id' s).smul_const (v x)).const_add x)
  exact (hf.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s hd

theorem line_vector (hv : Continuous v) (t : ℝ) {f : Vec → Vec} (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun s : ℝ => ∫ x, pair (v x) (f (x + s • v x)) ∂b.mass)
      (∫ x, pair (v x) (fderiv ℝ f (x + t • v x) (v x)) ∂b.mass) t := by
  have hmap : Continuous (fun p : ℝ × Vec => p.2 + p.1 • v p.2) :=
    continuous_snd.add (continuous_fst.smul (hv.comp continuous_snd))
  have hd := ((hf.continuous_fderiv le_rfl).comp hmap).clm_apply (hv.comp continuous_snd)
  refine compact_rate b.compact b.mass_inside t
    (F := fun s x => pair (v x) (f (x + s • v x)))
    (D := fun s x => pair (v x) (fderiv ℝ f (x + s • v x) (v x))) ?_ ?_ ?_
  · intro s
    refine continuous_finset_sum _ fun i _ => ?_
    exact ((continuous_apply i).comp hv).mul
      ((continuous_apply i).comp (hf.continuous.comp (continuous_id.add (hv.const_smul s))))
  · exact continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp (hv.comp continuous_snd)).mul ((continuous_apply i).comp hd)
  · intro x s
    have hs : HasDerivAt (fun u : ℝ => x + u • v x) (v x) s := by
      simpa using (((hasDerivAt_id' s).smul_const (v x)).const_add x)
    have h := (hf.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s hs
    exact HasDerivAt.sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.mp h i).const_mul (v x i)

variable (d : Drift) (c t : ℝ)

theorem flight_position (x : Vec) : (d.flight c).pos t x = x + t • d.launch c x := by
  simp only [flight,launch,dilation,add_smul,one_smul,smul_add,smul_smul,add_assoc,mul_comm c t]

theorem flight_F (x : Vec) :
    (d.flight c).F t x = dilation c t • eye + t • spatial d.U x := by
  funext i j
  change fderiv ℝ (fun y : Vec => dilation c t • id y + t • d.U y) x (Pi.single j 1) i = _
  rw [(((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (dilation c t)).add
    ((d.smooth.differentiable le_rfl x).hasFDerivAt.const_smul t)).fderiv]
  simp [spatial,Pi.single_apply,eye,eq_comm]

theorem flight_J (hp : 0 < dilation c t) (x : Vec) :
    (d.flight c).J t x = dilation c t ^ 3 := by
  rw [Motion.J,flight_F,show dilation c t • eye + t • spatial d.U x =
      dilation c t • (eye + (t / dilation c t) • spatial d.U x) by
        rw [smul_add,smul_smul,mul_div_cancel₀ _ hp.ne']]
  generalize he : eye + (t / dilation c t) • spatial d.U x = A
  have h : jac A = 1 := he ▸ d.unit x (t / dilation c t)
  change Matrix.det (dilation c t • Matrix.of A) = _
  change Matrix.det (Matrix.of A) = 1 at h
  rw [Matrix.det_smul,h,mul_one]
  simp [Axis]

theorem flight_Y (hp : 0 < dilation c t) (x : Vec) :
    (d.flight c).Y c t x = x + (t / dilation c t) • d.U x := by
  simp only [Motion.Y,flight,smul_add,inv_smul_smul₀ hp.ne',smul_smul,div_eq_inv_mul]

theorem flight_Z (x : Vec) : (d.flight c).Z c t x = d.U x := by
  funext i
  simp only [Motion.Z,flight,launch,dilation,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem shear_mem : ∀ᵐ x ∂b.shear, x ∈ b.solid := by
  have hz := ae_iff.mp (ae_restrict_mem (b.compact.measurableSet.inter b.hard)
    (μ := b.vol))
  rw [ae_iff,Body.shear,Measure.smul_apply]
  exact (congrArg (b.rigidity • ·) hz).trans (smul_zero _)

theorem quiet_ae (hq : d.quiet b) : ∀ᵐ x ∂b.shear, spatial d.U x = 0 := by
  filter_upwards [shear_mem b] with x hx
  exact show x ∈ {y | spatial d.U y = 0} from interior_subset (hq (subset_closure hx))

theorem shear_gradient (hq : ∀ᵐ x ∂b.shear, spatial d.U x = 0) :
    ∀ᵐ x ∂b.shear, (d.flight c).F t x = dilation c t • eye := by
  filter_upwards [hq] with x hz
  rw [flight_F,hz,smul_zero,add_zero]

theorem flight_ambient (hp : 0 < dilation c t) (x : Vec) :
    (d.flight c).ambient b c t x = b.pressure / dilation c t ^ 3 := by
  rw [Motion.ambient,exterior,flight_J d c t hp]
  have h := hp.ne'
  field_simp
  ring

theorem flight_stress (hq : ∀ᵐ x ∂b.shear, spatial d.U x = 0) (A : Vec → Mat) :
    (fun x => work ((d.flight c).F t x) (A x)) =ᵐ[b.shear] (fun _ => 0) := by
  filter_upwards [shear_gradient b d c t hq] with x hx
  rw [hx,work_scale]

theorem flight_strain (hq : ∀ᵐ x ∂b.shear, spatial d.U x = 0) :
    (d.flight c).strain t =ᵐ[b.shear] (fun _ => 0) := by
  filter_upwards [shear_gradient b d c t hq] with x hx
  rw [Motion.strain,hx,elastic_scale]

theorem launch_continuous : Continuous (d.launch c) :=
  (continuous_id.const_smul _).add d.smooth.continuous

theorem flight_regular (hq : ∀ᵐ x ∂b.shear, spatial d.U x = 0) (hp : 0 < dilation c t) :
    (d.flight c).Regular b c t := by
  refine ⟨(continuous_id.const_smul _).add (d.smooth.continuous.const_smul _),
    d.launch_continuous c,?_,?_,?_,?_,?_⟩
  · intro x _
    simp only [flight_position]
    simpa using (((hasDerivAt_id' t).smul_const (d.launch c x)).const_add x)
  · exact Eventually.of_forall fun x => by rw [flight_J d c t hp]; exact pow_pos hp _
  · exact (integrable_const _).congr (flight_strain b d c t hq).symm
  · rw [show (d.flight c).compression b t = fun _ => b.pressure / dilation c t ^ 3 from
      funext fun x => by rw [Motion.compression,flight_J d c t hp]]
    exact integrable_const _
  · exact (integrable_const _).congr (Eventually.of_forall fun x =>
      (flight_ambient b d c t hp x).symm)

theorem flight_momentum (hq : ∀ᵐ x ∂b.shear, spatial d.U x = 0) (hp : 0 < dilation c t) :
    (d.flight c).Momentum b c t := by
  intro f hf
  have hs : (d.flight c).tension f t =ᵐ[b.shear] (fun _ => 0) :=
    flight_stress b d c t hq (fun x => spatial f ((d.flight c).pos t x))
  have ht : (d.flight c).traction b c f t = fun _ => 0 := by
    funext x
    rw [Motion.traction,Motion.compression,flight_J d c t hp,flight_ambient b d c t hp,
      sub_self,zero_mul]
  rw [ht,integral_congr_ae hs]
  refine ⟨(integrable_const _).congr hs.symm,integrable_const _,?_⟩
  simp only [integral_zero,sub_zero,add_zero,Motion.transport,flight_position]
  exact line_vector b (d.launch_continuous c) t hf

theorem flight_load (hp : 0 < dilation c t) :
    (d.flight c).load b c t = b.base / dilation c t ^ 3 := by
  simp only [Motion.load,flight_ambient b d c t hp,integral_div,Body.base]

theorem flight_total (hq : ∀ᵐ x ∂b.shear, spatial d.U x = 0) (hp : 0 < dilation c t) :
    (d.flight c).total b c t =
      (d.flight c).kinetic b 0 + 2 * (b.base / dilation c t ^ 3) := by
  have hs : (d.flight c).stored b t = 0 := by
    rw [Motion.stored,integral_congr_ae (flight_strain b d c t hq),integral_zero]
  have hi : (d.flight c).internal b t = b.base / dilation c t ^ 3 := by
    simp only [Motion.internal,Motion.compression,flight_J d c t hp,integral_div,Body.base]
  have hk : (d.flight c).kinetic b t = (d.flight c).kinetic b 0 := rfl
  rw [Motion.total,flight_load b d c t hp,hs,hi,hk]
  ring

theorem flight_energy (hq : ∀ᵐ x ∂b.shear, spatial d.U x = 0) (hp : 0 < dilation c t) :
    HasDerivAt ((d.flight c).total b c)
      (-6 * rate c t * (d.flight c).load b c t) t := by
  rw [flight_load b d c t hp]
  refine HasDerivAt.congr_of_eventuallyEq (f := fun s =>
    (d.flight c).kinetic b 0 + 2 * (b.base / dilation c s ^ 3)) ?_ ?_
  · refine (((potential_rate hp b.base).const_mul 2).const_add _).congr_deriv ?_
    ring
  · filter_upwards [(dilation_rate c t).continuousAt.eventually (Ioi_mem_nhds hp)] with s hs
    exact flight_total b d c s hq hs

theorem clock_rate (hp : 0 < dilation c t) :
    HasDerivAt (fun s => s / dilation c s) (1 / dilation c t ^ 2) t := by
  refine ((hasDerivAt_id' t).div (dilation_rate c t) hp.ne').congr_deriv ?_
  unfold dilation
  ring

theorem flight_frame_mass (hp : 0 < dilation c t) :
    (d.flight c).FrameMass b c t := by
  intro f hf
  have h := (line_scalar b d.smooth.continuous (t / dilation c t) hf).comp t
    (clock_rate c t hp)
  simp only [flight_Z,flight_Y d c t hp,integral_div]
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [(dilation_rate c t).continuousAt.eventually (Ioi_mem_nhds hp)] with s hs
    simp only [Function.comp_apply,flight_Y d c s hs]

theorem flight_frame_momentum (hq : ∀ᵐ x ∂b.shear, spatial d.U x = 0) (hp : 0 < dilation c t) :
    (d.flight c).FrameMomentum b c t := by
  intro f hf
  have hs : (d.flight c).frameWork f c t =ᵐ[b.shear] (fun _ => 0) :=
    flight_stress b d c t hq (fun x => spatial f ((d.flight c).Y c t x))
  have ht : (d.flight c).frameLoad b f c t = fun _ => 0 := by
    funext x
    rw [Motion.frameLoad,Motion.compression,flight_J d c t hp,flight_ambient b d c t hp,
      sub_self,zero_mul]
  rw [ht,integral_congr_ae hs]
  refine ⟨(integrable_const _).congr hs.symm,integrable_const _,?_⟩
  have h := (line_vector b d.smooth.continuous (t / dilation c t) hf).comp t
    (clock_rate c t hp)
  simp only [integral_zero,sub_zero,add_zero,Motion.flux,flight_Z,flight_Y d c t hp,integral_div]
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [(dilation_rate c t).continuousAt.eventually (Ioi_mem_nhds hp)] with s hpos
    simp only [Function.comp_apply,flight_Y d c s hpos]

theorem flight_flow (d : Drift) (b : Body) (c T : ℝ)
    (hq : ∀ᵐ x ∂b.shear, spatial d.U x = 0) (hp : ∀ t ∈ Icc 0 T, 0 < dilation c t) :
    (d.flight c).Flow b d c T := by
  refine ⟨⟨fun t ht => flight_regular b d c t hq (hp t ht),?_,
    fun t ht => flight_momentum b d c t hq (hp t ht),
    fun t ht => ⟨_,flight_energy b d c t hq (hp t ht),by simp⟩⟩,
    ?_,fun _ _ => rfl,?_,fun t _ => flight_frame_mass b d c t,
    fun t _ => flight_frame_momentum b d c t hq⟩
  · intro t _ f hf
    simp only [flight_position]
    exact line_scalar b (d.launch_continuous c) t hf
  · intro x _
    simp [flight_position]
  · simp only [flight_position]
    exact continuous_snd.add (continuous_fst.smul ((d.launch_continuous c).comp continuous_snd))

end Kasumi.FreeBoundary.Drift
end

#print axioms Kasumi.FreeBoundary.Drift.line_scalar
#print axioms Kasumi.FreeBoundary.Drift.line_vector
#print axioms Kasumi.FreeBoundary.Drift.flight_position
#print axioms Kasumi.FreeBoundary.Drift.flight_F
#print axioms Kasumi.FreeBoundary.Drift.flight_J
#print axioms Kasumi.FreeBoundary.Drift.flight_Y
#print axioms Kasumi.FreeBoundary.Drift.flight_Z
#print axioms Kasumi.FreeBoundary.Drift.shear_mem
#print axioms Kasumi.FreeBoundary.Drift.quiet_ae
#print axioms Kasumi.FreeBoundary.Drift.shear_gradient
#print axioms Kasumi.FreeBoundary.Drift.flight_ambient
#print axioms Kasumi.FreeBoundary.Drift.flight_stress
#print axioms Kasumi.FreeBoundary.Drift.flight_strain
#print axioms Kasumi.FreeBoundary.Drift.launch_continuous
#print axioms Kasumi.FreeBoundary.Drift.flight_regular
#print axioms Kasumi.FreeBoundary.Drift.flight_momentum
#print axioms Kasumi.FreeBoundary.Drift.flight_load
#print axioms Kasumi.FreeBoundary.Drift.flight_total
#print axioms Kasumi.FreeBoundary.Drift.flight_energy
#print axioms Kasumi.FreeBoundary.Drift.clock_rate
#print axioms Kasumi.FreeBoundary.Drift.flight_frame_mass
#print axioms Kasumi.FreeBoundary.Drift.flight_frame_momentum
#print axioms Kasumi.FreeBoundary.Drift.flight_flow
