import ImpactLensExactShape
import ImpactCylinderRimRank

/-! Symbolic five-row response matrix. Each entry is a rational function of the geometric input. A common total is carried separately. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


variable (d : Shape)

/-- Coefficients of the departure from the unit-width reading divided by p. -/
def weights : Fin 5 → Channels :=
  ![![0,0,0,0,0],
    ![0,1,1,1,1],
    ![0,(d.a+d.b-high d.h)/2,cube d.h d.a,(cube d.h d.b-cube d.h (high d.h))/7,0],
    ![0,(low d.h-d.a+2-d.b)/2,cube d.h (low d.h)-cube d.h d.a,(8-cube d.h d.b)/7,0],
    ![0,low d.h/2,cube d.h (low d.h),0,0]]

theorem signatures (i : Fin 5) :
    Signature (mask d i) (weights d i 1) (weights d i 2) (weights d i 3) (weights d i 4) := by
  have hl := d.floor.trans ((sweep d.pos _).le.trans d.left)
  have hr := (d.right.trans ((sweep d.pos _).le.trans d.roof))
  have h₁ := lower d.pos d.floor (d.left.trans
    ((sweep d.pos _).le.trans (left_end d.h).le))
  have h₂ := lower d.pos hl (left_end d.h).le
  have h₃ := upper d.pos (right_end d.h).ge hr
  have h₄ := upper d.pos ((right_end d.h).ge.trans ((sweep d.pos _).le.trans d.right)) d.roof
  fin_cases i
  · exact uniform 0
  · exact uniform 1
  · convert sum (diff (uniform 1) h₁) (diff h₃ h₄) using 1 <;> simp [weights,mask] <;> ring
  · convert sum (diff h₁ h₂) h₄ using 1 <;> simp [weights,mask]
    ring
  convert diff (uniform 1) h₂ using 1 <;> simp [weights,mask]
  ring

variable {p : ℝ} (hp : 0 < p)

def layout (i : Fin 5) : Lens where
  span := fun y => 1+p*mask d i y
  smooth := contDiff_const.add (contDiff_const.mul (signatures d i).regular)
  positive := fun y => add_pos_of_pos_of_nonneg one_pos (mul_nonneg hp.le (bounded d i y).1)

theorem capped (i : Fin 5) : withinCap p (layout d hp i) := by
  intro y
  obtain ⟨hl,hu⟩ := bounded d i y
  exact ⟨le_add_of_nonneg_right (mul_nonneg hp.le hl),
    add_le_add_left (mul_le_of_le_one_right hp.le hu) _⟩

def response (p : ℝ) (x : Channels) (i : Fin 5) :=
  rawTotal x + p*(∑ j, weights d i j*x j)

theorem matrix_eq (c : Rim.Arc) (x : Channels) :
    lensDesign c (layout d hp) x = response d p x := by
  funext i
  have hs := sum (uniform 1) (scale p (signatures d i))
  have hz : weights d i 0 = 0 := by fin_cases i <;> simp [weights]
  change lensForm c (layout d hp i) x = _
  simp only [lensForm,LinearMap.coe_mk,AddHom.coe_mk,zeroth_band,lower_band,upper_band,
    layout,hs.mass,hs.fluid,hs.solid,hs.seam,response,rawTotal,Fin.sum_univ_five,hz]
  ring

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.signatures
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.capped
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.matrix_eq
