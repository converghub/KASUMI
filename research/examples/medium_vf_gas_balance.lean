import medium_vf_gas_rates

/-! From material rates to conservative Cartesian fluxes. The pressure
work in the total energy flux uses the full normal stress. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial

structure GasLaws (c a κ : ℝ) (F : ℝ → ℝ) (t X Y Z : ℝ) : Prop where
  mass : Dt c (gasRho c) t X Y Z = -gasRho c t X Y Z * gasDiv c F t X Y Z
  momentumX : gasRho c t X Y Z * Dt c (gasU c) t X Y Z = -dX (gasTraction c a κ) t X Y Z
  momentumY : gasRho c t X Y Z * Dt c (gasV c) t X Y Z = -dY (gasTraction c a κ) t X Y Z
  axial : Dt c (gasW c F) t X Y Z = 0
  internal : gasRho c t X Y Z * Dt c (gasE c a κ) t X Y Z =
    -gasTraction c a κ t X Y Z * gasDiv c F t X Y Z

/-- Specific quantity f, with an additional isotropic work term p. -/
def gasFlux (c : ℝ) (F : ℝ → ℝ) (p f : GasField) (t X Y Z : ℝ) :=
  dTime (gasRho c*f) t X Y Z +
    dX ((gasRho c*f + p)*gasU c) t X Y Z +
    dY ((gasRho c*f + p)*gasV c) t X Y Z +
    dZ ((gasRho c*f + p)*gasW c F) t X Y Z

structure GasConservation (c a κ : ℝ) (F : ℝ → ℝ) (t X Y Z : ℝ) : Prop where
  mass : dTime (gasRho c) t X Y Z +
    dX (gasRho c*gasU c) t X Y Z + dY (gasRho c*gasV c) t X Y Z +
    dZ (gasRho c*gasW c F) t X Y Z = 0
  momentumX : gasFlux c F 0 (gasU c) t X Y Z + dX (gasTraction c a κ) t X Y Z = 0
  momentumY : gasFlux c F 0 (gasV c) t X Y Z + dY (gasTraction c a κ) t X Y Z = 0
  momentumZ : gasFlux c F 0 (gasW c F) t X Y Z + dZ (gasTraction c a κ) t X Y Z = 0
  energy : gasFlux c F (gasTraction c a κ) (gasEnergy c a κ F) t X Y Z = 0

variable {c a κ t X Y Z : ℝ} {F : ℝ → ℝ}
  {rt rx ry ut ux uy vt vx vy wt wx wy et ex ey pt px py : ℝ}

theorem gas_energy_rate (he : GasRate (gasE c a κ) t X Y Z et ex ey)
    (hu : GasRate (gasU c) t X Y Z ut ux uy) (hv : GasRate (gasV c) t X Y Z vt vx vy)
    (hw : GasRate (gasW c F) t X Y Z wt wx wy) :
    GasRate (gasEnergy c a κ F) t X Y Z
      (et + gasU c t X Y Z*ut + gasV c t X Y Z*vt + gasW c F t X Y Z*wt)
      (ex + gasU c t X Y Z*ux + gasV c t X Y Z*vx + gasW c F t X Y Z*wx)
      (ey + gasU c t X Y Z*uy + gasV c t X Y Z*vy + gasW c F t X Y Z*wy) := by
  refine ⟨?_,?_,?_,?_⟩
  · refine (he.time.add ((((hu.time.pow 2).add (hv.time.pow 2)).add
      (hw.time.pow 2)).div_const 2)).congr_deriv ?_
    norm_num
    ring
  · refine (he.first.add ((((hu.first.pow 2).add (hv.first.pow 2)).add
      (hw.first.pow 2)).div_const 2)).congr_deriv ?_
    norm_num
    ring
  · refine (he.second.add ((((hu.second.pow 2).add (hv.second.pow 2)).add
      (hw.second.pow 2)).div_const 2)).congr_deriv ?_
    norm_num
    ring
  · refine (he.axis.add ((((hu.axis.pow 2).add (hv.axis.pow 2)).add
      (hw.axis.pow 2)).div_const 2)).congr_deriv ?_
    simp

theorem gas_flux_rate (h : GasLaws c a κ F t X Y Z)
    (hr : GasRate (gasRho c) t X Y Z rt rx ry)
    (hu : GasRate (gasU c) t X Y Z ut ux uy) (hv : GasRate (gasV c) t X Y Z vt vx vy)
    (hw : GasRate (gasW c F) t X Y Z wt wx wy)
    {p f : GasField} (hp : GasRate p t X Y Z pt px py) (hf : GasRate f t X Y Z et ex ey) :
    gasFlux c F p f t X Y Z = gasRho c t X Y Z * Dt c f t X Y Z +
      p t X Y Z * gasDiv c F t X Y Z + gasU c t X Y Z*dX p t X Y Z +
      gasV c t X Y Z*dY p t X Y Z := by
  have hm := h.mass
  rw [material_rate hr,gasDiv,dX,dY,dZ,hu.first.deriv,hv.second.deriv,hw.axis.deriv] at hm
  have hZ : dZ ((gasRho c*f + p)*gasW c F) t X Y Z = 0 :=
    ((((hr.axis.mul hf.axis).add hp.axis).mul hw.axis).congr_deriv (by ring)).deriv
  rw [material_rate hf,gasFlux,hZ]
  simp only [gasDiv,dTime,dX,dY,dZ,Pi.mul_apply,Pi.add_apply,
    (hr.time.mul hf.time).deriv,(((hr.first.mul hf.first).add hp.first).mul hu.first).deriv,
    (((hr.second.mul hf.second).add hp.second).mul hv.second).deriv,
    hu.first.deriv,hv.second.deriv,hw.axis.deriv,hp.first.deriv,hp.second.deriv]
  linear_combination f t X Y Z * hm

theorem gas_conservation (h : GasLaws c a κ F t X Y Z)
    (hr : GasRate (gasRho c) t X Y Z rt rx ry)
    (hu : GasRate (gasU c) t X Y Z ut ux uy) (hv : GasRate (gasV c) t X Y Z vt vx vy)
    (hw : GasRate (gasW c F) t X Y Z wt wx wy)
    (hp : GasRate (gasTraction c a κ) t X Y Z pt px py)
    (he : GasRate (gasE c a κ) t X Y Z et ex ey) :
    GasConservation c a κ F t X Y Z := by
  have zero : GasRate 0 t X Y Z 0 0 0 :=
    ⟨hasDerivAt_const t 0,hasDerivAt_const X 0,hasDerivAt_const Y 0,hasDerivAt_const Z 0⟩
  have adv {f : GasField} {τ x y : ℝ} (hf : GasRate f t X Y Z τ x y) :
      gasFlux c F 0 f t X Y Z = gasRho c t X Y Z * Dt c f t X Y Z := by
    rw [gas_flux_rate h hr hu hv hw zero hf,dX,dY,zero.first.deriv,zero.second.deriv]
    simp
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hm := h.mass
    rw [material_rate hr,gasDiv,dX,dY,dZ,hu.first.deriv,hv.second.deriv,hw.axis.deriv] at hm
    have hZ : dZ (gasRho c*gasW c F) t X Y Z = 0 :=
      ((hr.axis.mul hw.axis).congr_deriv (by ring)).deriv
    rw [hZ]
    simp only [dTime,dX,dY,Pi.mul_apply,hr.time.deriv,(hr.first.mul hu.first).deriv,
      (hr.second.mul hv.second).deriv]
    linear_combination hm
  · rw [adv hu,h.momentumX,neg_add_cancel]
  · rw [adv hv,h.momentumY,neg_add_cancel]
  · rw [adv hw,h.axial,dZ,hp.axis.deriv,mul_zero,add_zero]
  · have hE : Dt c (gasEnergy c a κ F) t X Y Z =
        Dt c (gasE c a κ) t X Y Z + gasU c t X Y Z*Dt c (gasU c) t X Y Z +
        gasV c t X Y Z*Dt c (gasV c) t X Y Z + gasW c F t X Y Z*Dt c (gasW c F) t X Y Z := by
      rw [material_rate (gas_energy_rate he hu hv hw),material_rate he,material_rate hu,
        material_rate hv,material_rate hw]
      ring
    rw [gas_flux_rate h hr hu hv hw hp (gas_energy_rate he hu hv hw),hE,h.axial]
    linear_combination h.internal + gasU c t X Y Z * h.momentumX + gasV c t X Y Z * h.momentumY

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_energy_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_flux_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_conservation
