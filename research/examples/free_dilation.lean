import free_pde

/-!
The pressure-driven boundary follows the material dilation. At every label
the compression term and the work of the exterior pressure agree. The
result holds before the first collapse, including for a contracting body.
-/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled hiding elastic
open Set MeasureTheory

def radial (c : ℝ) : Motion :=
  ⟨fun t x => dilation c t • x, fun _ x => c • x⟩

theorem radial_gradient (c t : ℝ) (x : Vec) :
    (radial c).F t x = dilation c t • eye := by
  funext i j
  change fderiv ℝ (fun y : Vec => dilation c t • id y) x (Pi.single j 1) i = _
  rw [((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (dilation c t)).fderiv]
  simp [Pi.single_apply,eye,eq_comm]

theorem radial_jac (c t : ℝ) (x : Vec) :
    (radial c).J t x = dilation c t ^ 3 := by
  rw [Motion.J,radial_gradient,jac]
  change Matrix.det (dilation c t • Matrix.of eye) = _
  rw [Matrix.det_smul,matrix_eye,Matrix.det_one,mul_one]
  simp [Axis]

theorem radial_ambient (b : Body) (c t : ℝ) (x : Vec) :
    (radial c).ambient b c t x = b.pressure / dilation c t ^ 3 := by
  rw [Motion.ambient,exterior,radial_jac]
  by_cases h : dilation c t = 0
  · simp [h]
  field_simp
  ring

theorem radial_load (b : Body) (c t : ℝ) :
    (radial c).load b c t = b.base / dilation c t ^ 3 := by
  simp only [Motion.load,radial_ambient,integral_div,Body.base]

theorem radial_internal (b : Body) (c t : ℝ) :
    (radial c).internal b t = b.base / dilation c t ^ 3 := by
  simp only [Motion.internal,Motion.compression,radial_jac,integral_div,Body.base]

theorem radial_total (b : Body) (c t : ℝ) :
    (radial c).total b c t =
      (radial c).kinetic b 0 + 2 * (b.base / dilation c t ^ 3) := by
  have hs : (radial c).stored b t = 0 := by
    simp only [Motion.stored,Motion.strain,radial_gradient,elastic_scale,integral_zero]
  have hk : (radial c).kinetic b t = (radial c).kinetic b 0 := rfl
  rw [Motion.total,radial_load,radial_internal,hs,hk]
  ring

theorem radial_regular (b : Body) (c t : ℝ) (hp : 0 < dilation c t) :
    (radial c).Regular b c t := by
  refine ⟨continuous_id.const_smul _,continuous_id.const_smul _,
    fun x _ => scale_rate x c t,?_,?_,?_,?_⟩
  · exact Filter.Eventually.of_forall fun x => by rw [radial_jac]; exact pow_pos hp _
  · rw [show (radial c).strain t = fun _ => 0 from
      funext fun x => by rw [Motion.strain,radial_gradient,elastic_scale]]
    exact integrable_const _
  · rw [show (radial c).compression b t = fun _ => b.pressure / dilation c t ^ 3 from
      funext fun x => by rw [Motion.compression,radial_jac]]
    exact integrable_const _
  · rw [show (radial c).ambient b c t = fun _ => b.pressure / dilation c t ^ 3 from
      funext (radial_ambient b c t)]
    exact integrable_const _

theorem radial_momentum (b : Body) (c t : ℝ) :
    (radial c).Momentum b c t := by
  intro f hf
  have hs : (radial c).tension f t = fun _ => 0 := by
    funext x
    rw [Motion.tension,radial_gradient,work_scale]
  have hp : (radial c).traction b c f t = fun _ => 0 := by
    funext x
    rw [Motion.traction,Motion.compression,radial_jac,radial_ambient,sub_self,zero_mul]
  rw [hs,hp]
  refine ⟨integrable_const _,integrable_const _,?_⟩
  simp only [integral_zero,sub_zero,add_zero]
  exact vector_rate b.compact b.mass_inside c t hf

theorem radial_energy (b : Body) (c t : ℝ) (hp : 0 < dilation c t) :
    HasDerivAt ((radial c).total b c)
      (-6 * rate c t * (radial c).load b c t) t := by
  rw [show (radial c).total b c =
    (fun s => (radial c).kinetic b 0 + 2 * (b.base / dilation c s ^ 3)) from
      funext (radial_total b c),radial_load]
  refine (((potential_rate hp b.base).const_mul 2).const_add _).congr_deriv ?_
  ring

/-- Existence for a general material partition. Neither the volume
tests nor the momentum tests require a surface parametrization. -/
theorem radial_solution (b : Body) (c T : ℝ)
    (hp : ∀ t ∈ Icc 0 T, 0 < dilation c t) : (radial c).Solution b c T := by
  refine ⟨⟨fun t ht => radial_regular b c t (hp t ht),
    fun t _ _ hf => test_rate b.compact b.mass_inside c t hf,
    fun t _ => radial_momentum b c t,
    fun t ht => ⟨_,radial_energy b c t (hp t ht),by simp⟩⟩,?_,fun _ _ => rfl⟩
  intro x _
  simp [radial,dilation]

end Kasumi.FreeBoundary
end
#print axioms Kasumi.FreeBoundary.radial_gradient
#print axioms Kasumi.FreeBoundary.radial_jac
#print axioms Kasumi.FreeBoundary.radial_ambient
#print axioms Kasumi.FreeBoundary.radial_load
#print axioms Kasumi.FreeBoundary.radial_internal
#print axioms Kasumi.FreeBoundary.radial_total
#print axioms Kasumi.FreeBoundary.radial_regular
#print axioms Kasumi.FreeBoundary.radial_momentum
#print axioms Kasumi.FreeBoundary.radial_energy
#print axioms Kasumi.FreeBoundary.radial_solution
