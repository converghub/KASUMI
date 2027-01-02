import medium_vf_grid_base

/-! Cartesian fields on the expanding cylinder. Only bulk viscosity is
present, so the axial velocity can be any differentiable function of
the material volume label. The formulas extend through the axis. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial

abbrev GasField := ℝ → ℝ → ℝ → ℝ → ℝ

def label (c t X Y : ℝ) := (X^2 + Y^2)/(2*scale c t)
def gasLabel (c t X Y _Z : ℝ) := label c t X Y
def gasU (c t X _Y _Z : ℝ) := c*t*X/scale c t
def gasV (c t _X Y _Z : ℝ) := c*t*Y/scale c t
def gasW (c : ℝ) (F : ℝ → ℝ) (t X Y _Z : ℝ) := F (label c t X Y)
def gasRho (c t _X _Y _Z : ℝ) := 1/scale c t
def gasE (c a κ t X Y _Z : ℝ) := invariant c a κ t (label c t X Y)/scale c t
def gasP (c a κ t X Y _Z : ℝ) := invariant c a κ t (label c t X Y)/(scale c t)^2
def gasTraction (c a κ t X Y _Z : ℝ) := effective c a κ t (label c t X Y)

def gasEnergy (c a κ : ℝ) (F : ℝ → ℝ) (t X Y Z : ℝ) :=
  gasE c a κ t X Y Z + (gasU c t X Y Z ^ 2 + gasV c t X Y Z ^ 2 + gasW c F t X Y Z ^ 2)/2

def dTime (f : GasField) (t X Y Z : ℝ) := deriv (fun s => f s X Y Z) t
def dX (f : GasField) (t X Y Z : ℝ) := deriv (fun s => f t s Y Z) X
def dY (f : GasField) (t X Y Z : ℝ) := deriv (fun s => f t X s Z) Y
def dZ (f : GasField) (t X Y Z : ℝ) := deriv (f t X Y) Z

/-- For a Z-independent field the third spatial term vanishes. -/
def Dt (c : ℝ) (f : GasField) (t X Y Z : ℝ) :=
  dTime f t X Y Z + gasU c t X Y Z*dX f t X Y Z + gasV c t X Y Z*dY f t X Y Z

def gasDiv (c : ℝ) (F : ℝ → ℝ) (t X Y Z : ℝ) :=
  dX (gasU c) t X Y Z + dY (gasV c) t X Y Z + dZ (gasW c F) t X Y Z

def gasCurl (c : ℝ) (F : ℝ → ℝ) (t X Y Z : ℝ) :=
  (dY (gasW c F) t X Y Z - dZ (gasV c) t X Y Z,
   dZ (gasU c) t X Y Z - dX (gasW c F) t X Y Z,
   dX (gasV c) t X Y Z - dY (gasU c) t X Y Z)

structure GasRate (f : GasField) (t X Y Z ft fx fy : ℝ) : Prop where
  time : HasDerivAt (fun s => f s X Y Z) ft t
  first : HasDerivAt (fun s => f t s Y Z) fx X
  second : HasDerivAt (fun s => f t X s Z) fy Y
  axis : HasDerivAt (f t X Y) 0 Z

theorem material_rate {f : GasField} {t X Y Z ft fx fy : ℝ}
    (h : GasRate f t X Y Z ft fx fy) (c : ℝ) :
    Dt c f t X Y Z = ft + gasU c t X Y Z*fx + gasV c t X Y Z*fy := by
  rw [Dt,dTime,dX,dY,h.time.deriv,h.first.deriv,h.second.deriv]

theorem gas_scale_rate (c t : ℝ) : HasDerivAt (scale c) (2*c*t) t := by
  refine ((((hasDerivAt_id' t).pow 2).const_mul c).const_add 1).congr_deriv ?_
  norm_num
  ring

structure GasWall (c a κ t X Y : ℝ) : Prop where
  trace : label c t X Y = 1/2
  stress : ∀ Z, gasTraction c a κ t X Y Z = effective c a κ t (1/2)
  motion : HasDerivAt (fun s => Real.sqrt (scale c s)) (c*t/Real.sqrt (scale c t)) t
  normal : ∀ Z, (X*gasU c t X Y Z + Y*gasV c t X Y Z)/Real.sqrt (scale c t) =
    c*t/Real.sqrt (scale c t)
  tangential : ∀ F Z, gasW c F t X Y Z = F (1/2)

theorem gas_wall {c : ℝ} (hc : 0 < c) (a κ t : ℝ) {X Y : ℝ}
    (hr : X^2 + Y^2 = scale c t) : GasWall c a κ t X Y := by
  have hs := scale_pos hc t
  have hx : label c t X Y = 1/2 := by
    rw [label,hr]
    field_simp
    ring
  refine ⟨hx,fun Z => by rw [gasTraction,hx],?_,?_,fun F Z => by rw [gasW,hx]⟩
  · refine ((gas_scale_rate c t).sqrt hs.ne').congr_deriv ?_
    have := Real.sqrt_pos.mpr hs
    field_simp
    ring
  · intro Z
    apply congrArg (· / Real.sqrt (scale c t))
    unfold gasU gasV
    field_simp
    linear_combination c*t*hr

/-- Heating per unit angle and unit axial length, with area measure r dr. -/
theorem gas_heating {c : ℝ} (hc : 0 < c) (κ t : ℝ) :
    scale c t / 2 * (κ * (2*c*t / scale c t)^2) = κ * (2*c*t)^2 / (2*scale c t) := by
  have := scale_pos hc t
  field_simp
  ring

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.material_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_scale_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_wall
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.gas_heating
