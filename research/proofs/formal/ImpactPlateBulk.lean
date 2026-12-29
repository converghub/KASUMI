import ImpactPlateLaw

/-! Smooth currents and conservation in each sheared plate chart. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Finset

variable (d : Setup) (a : Solid.Material) (v : ℝ) (b : Bool)

theorem plate_velocity_smooth (i : Axis) :
    ContDiff ℝ 1 (fun z => (plate d a v b).v z i) := by
  fin_cases i
  · exact contDiff_const (c := v)
  · exact contDiff_const (c := (0 : ℝ))
  · exact contDiff_const.mul ((contDiff_apply ℝ ℝ (2 : Slot)).add contDiff_const)

theorem plate_deformation_smooth (i j : Axis) :
    ContDiff ℝ 1 (fun z => (plate d a v b).F z i j) := by
  have h : ContDiff ℝ 1 (fun z : X => accumulated d (z 0)) :=
    ((contDiff_apply ℝ ℝ (0 : Slot)).sub contDiff_const).mul contDiff_const
  fin_cases i <;> fin_cases j <;> simp [plate,distortion] <;> first | exact contDiff_const | exact h

theorem plate_stress_smooth (i j : Axis) :
    ContDiff ℝ 1 (fun z => stress (plate d a v b) z i j) := by
  let B := plate d a v b
  have hf := plate_deformation_smooth d a v b
  have hg (k l : Axis) : ContDiff ℝ 1 (fun z => Solid.transverse (B.F z) k l) := by
    unfold Solid.transverse green gram
    split
    · exact contDiff_const
    · exact (ContDiff.sum (s := univ) fun m _ => (hf m k).mul (hf m l)).sub contDiff_const
  have hs (k : Axis) : ContDiff ℝ 1 (fun z => stretch (B.F z) (Solid.transverse (B.F z)) i k) :=
    ContDiff.sum (s := univ) fun l _ => (hf i l).mul (hg l k)
  have he : ContDiff ℝ 1 (fun z => elastic (stretch (B.F z) (Solid.transverse (B.F z)))
      (B.F z) i j) :=
    ContDiff.sum (s := univ) fun k _ => (hs k).mul (hf j k)
  simp only [stress,plate_grad]
  simp only [plate,Solid.elastic_formula,distortion_jac]
  exact (contDiff_const.add (contDiff_const.mul (contDiff_const.add
    (contDiff_const.mul he)))).add contDiff_const

theorem plate_smooth (j : Channel) (k : Slot) :
    ContDiff ℝ 1 (j.flow (plate d a v b) k) := by
  let B := plate d a v b
  have hv := plate_velocity_smooth d a v b
  have hm (l : Slot) : ContDiff ℝ 1 (mass B l) := by
    cases l using Fin.cases with
    | zero => exact contDiff_const (c := a.ρ / Solid.stretchRatio a v * 1)
    | succ i => exact (contDiff_const (c := a.ρ / Solid.stretchRatio a v)).mul (hv i)
  have hp (i : Axis) (l : Slot) : ContDiff ℝ 1 (momentum B i l) := by
    refine ((hm l).mul (hv i)).sub ?_
    cases l using Fin.cases with
    | zero => exact contDiff_const (c := (0 : ℝ))
    | succ r => exact plate_stress_smooth d a v b i r
  have hu : ContDiff ℝ 1 (thermal B k) := by
    have he : ContDiff ℝ 1 B.e := by
      simp only [B,plate,rising]
      exact contDiff_const.add (contDiff_const.mul
        ((contDiff_apply ℝ ℝ (0 : Slot)).sub contDiff_const))
    refine ((hm k).mul he).add ?_
    cases k using Fin.cases <;> exact contDiff_const (c := (0 : ℝ))
  cases j with
  | density => exact hm k
  | impulse i => exact hp i k
  | caloric => exact hu
  | energy =>
    have hw : ContDiff ℝ 1 (fun z => B.W (B.F z)) := by
      have h : ContDiff ℝ 1 (fun z : X => accumulated d (z 0)) :=
        ((contDiff_apply ℝ ℝ (0 : Slot)).sub contDiff_const).mul contDiff_const
      simp only [B,plate_stored]
      exact contDiff_const.add (contDiff_const.mul
        ((contDiff_const.mul (h.pow 2)).add (h.pow 4)))
    have hk : ContDiff ℝ 1 (kinetic B) :=
      (ContDiff.sum (s := univ) fun i _ => (hv i).pow 2).div_const _
    exact (hu.add ((hm k).mul (hw.sub hk))).add
      (ContDiff.sum (s := univ) fun i _ => (hp i k).mul (hv i))

theorem plate_regular (z : X) : Regular (plate d a v b) z :=
  ⟨Solid.potential a,fun i => (plate_velocity_smooth d a v b i).differentiable le_rfl z,
    fun i j => (plate_deformation_smooth d a v b i j).differentiable le_rfl z,
    fun k => (plate_smooth d a v b .density k).differentiable le_rfl z,
    fun i k => (plate_smooth d a v b (.impulse i) k).differentiable le_rfl z,
    fun k => (plate_smooth d a v b .caloric k).differentiable le_rfl z,
    fun k => (plate_smooth d a v b .energy k).differentiable le_rfl z⟩

theorem plate_stationary {g : Scalar} {x : X} {k : Slot} (hg : DifferentiableAt ℝ g x)
    (h : ∀ s, g (ray k x s) = g x) : dx k g x = 0 := by
  have h' := along hg k
  simp_rw [h] at h'
  exact h'.unique (hasDerivAt_const _ _)

theorem plate_continuity (z : X) : divergence (mass (plate d a v b)) z = 0 := by
  refine sum_eq_zero fun k _ => plate_stationary ((plate_regular d a v b z).m k) ?_
  intro s
  cases k using Fin.cases with
  | zero => rfl
  | succ j =>
    simp only [mass,Fin.cases_succ]
    fin_cases j <;> simp +decide [plate,axial,y,ray,basis,Pi.single_apply]

theorem plate_impulse (z : X) (i : Axis) :
    divergence (momentum (plate d a v b) i) z = 0 := by
  refine sum_eq_zero fun k _ => plate_stationary ((plate_regular d a v b z).p i k) ?_
  intro s
  cases k using Fin.cases with
  | zero => simp +decide [momentum,mass,traction,plate,y,ray,basis,Pi.single_apply]
  | succ j =>
    simp only [momentum,mass,traction,Fin.cases_succ,stress,plate_grad]
    fin_cases j <;> simp +decide [plate,axial,y,ray,basis,Pi.single_apply]

theorem plate_thermal (z : X) :
    divergence (thermal (plate d a v b)) z = (a.ρ / Solid.stretchRatio a v) * solidRate d := by
  have hu := (plate_regular d a v b z).u
  have hs (j : Axis) : dx j.succ (thermal (plate d a v b) j.succ) z = 0 := by
    refine plate_stationary (hu _) ?_
    intro s
    simp only [thermal,mass,Fin.cases_succ]
    fin_cases j <;> simp +decide [plate,axial,y,ray,basis,Pi.single_apply]
  rw [divergence,Fin.sum_univ_succ]
  simp only [hs,sum_const_zero,add_zero]
  apply (along (hu 0) 0).unique
  have ht := ((hasDerivAt_id' (0 : ℝ)).const_add (z 0)).sub_const d.start
  simpa [thermal,mass,plate,rising,ray,basis] using
    (((ht.const_mul (solidRate d)).const_add
      (Solid.caloric a (Solid.stretchRatio a v))).const_mul (a.ρ / Solid.stretchRatio a v))

theorem plate_transport (z : X) (i j : Axis) :
    advect (plate d a v b) z i j = (plate d a v b).ρ z *
      stretch (grad (plate d a v b) z) ((plate d a v b).F z) i j := by
  have hs (k : Axis) : dF (plate d a v b) k.succ z i j = 0 := by
    refine plate_stationary ((plate_regular d a v b z).deform i j) ?_
    intro s
    simp [plate,ray,basis,Pi.single_apply]
  have ht : dF (plate d a v b) 0 z i j =
      stretch (grad (plate d a v b) z) ((plate d a v b).F z) i j := by
    have hd := ((hasFDerivAt_apply (𝕜:=ℝ) (0 : Slot) z).sub_const d.start).mul_const d.rate
    rw [plate_grad]
    fin_cases i <;> fin_cases j <;>
      simp [dF,dx,plate,stretch,Fin.sum_univ_three,distortion,accumulated,hd.fderiv,basis]
  rw [advect,Fin.sum_univ_succ,ht]
  simp only [hs,mul_zero,sum_const_zero,add_zero,mass,Fin.cases_zero,mul_one]

theorem plate_equations (d : Setup) (a : Solid.Material) {v : ℝ} (hv : v < a.c)
    (b : Bool) (z : X) : Equations (plate d a v b) z 0 0 := by
  have hr := plate_regular d a v b z
  have hp := plate_density d a hv b z
  refine ⟨hr,hp,(mul_pos d.damping hp).le,le_rfl,plate_continuity d a v b z,
    fun i => by simp [plate_impulse],?_,plate_transport d a v b z⟩
  have h := residual hr 0 0
  simp [plate_thermal,plate_work,plate_loss,defect,plate_continuity,plate_impulse,
    plate_transport,contract] at h
  exact h

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.plate_velocity_smooth
#print axioms Kasumi.Impact.Film.plate_deformation_smooth
#print axioms Kasumi.Impact.Film.plate_stress_smooth
#print axioms Kasumi.Impact.Film.plate_smooth
#print axioms Kasumi.Impact.Film.plate_regular
#print axioms Kasumi.Impact.Film.plate_stationary
#print axioms Kasumi.Impact.Film.plate_continuity
#print axioms Kasumi.Impact.Film.plate_impulse
#print axioms Kasumi.Impact.Film.plate_thermal
#print axioms Kasumi.Impact.Film.plate_transport
#print axioms Kasumi.Impact.Film.plate_equations
