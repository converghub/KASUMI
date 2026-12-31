import ImpactCylinderRimBox

/-! The transverse capillary power has a primitive on the entire observed
strip, including the two limiting endpoints. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def root (z : ℝ) := Real.sqrt (c.R^2-z^2)
def heightWork (z : ℝ) := Rim.gap c * (v 1 * z + v 2 * root c z)
def bandWork (T a b : ℝ) :=
  2*T*Rim.gap c * (v 1 * (b-a) + v 2 * (root c b - root c a))

theorem root_square {z : ℝ} (hz : |z| ≤ c.R/2) : 0 < c.R^2-z^2 := by
  have h : |z| < |c.R| := by rw [abs_of_pos c.radius]; linarith [c.radius]
  exact sub_pos.mpr (sq_lt_sq.mpr h)

theorem root_derivative {z : ℝ} (hz : |z| ≤ c.R/2) :
    HasDerivAt (root c) (-(z / root c z)) z := by
  have h := (((hasDerivAt_id' z).pow 2).const_sub (c.R^2)).sqrt (root_square c hz).ne'
  apply h.congr_deriv
  simp only [root]
  ring

theorem work_derivative {z : ℝ} (hz : |z| ≤ c.R/2) :
    HasDerivAt (heightWork c v) (powerDensity c v z) z := by
  have h := (((hasDerivAt_id' z).const_mul (v 1)).add
    ((root_derivative c hz).const_mul (v 2))).const_mul (Rim.gap c)
  apply h.congr_deriv
  unfold powerDensity root
  ring

variable {c} {T a b : ℝ}

theorem power_primitive (h : Band c a b) :
    (∫ z in a..b, powerDensity c v z) = heightWork c v b - heightWork c v a := by
  have hz (z : ℝ) (h₁ : z ∈ uIcc a b) : |z| ≤ c.R/2 := by
    rw [uIcc_of_le h.ordered.le] at h₁
    exact abs_le.mpr ⟨h.left.trans h₁.1,h₁.2.trans h.right⟩
  have hs : ContinuousOn (root c) (uIcc a b) :=
    fun z h₁ => (root_derivative c (hz _ h₁)).continuousAt.continuousWithinAt
  have hp : ContinuousOn (powerDensity c v) (uIcc a b) :=
    continuousOn_const.mul (continuousOn_const.sub ((continuousOn_id.div hs
      (fun z h₁ => (Real.sqrt_pos.mpr (root_square c (hz _ h₁))).ne')).mul continuousOn_const))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ h₁ => work_derivative c v (hz _ h₁))
    hp.intervalIntegrable

theorem work_formula (T : ℝ) (h : Band c a b) :
    (∫ z in a..b, powerDensity c v z) * (T*2) = bandWork c v T a b := by
  rw [power_primitive v h]
  unfold heightWork bandWork
  ring

theorem force_profile (c : Arc) (y : Vec) (hy : |y 2| < c.R/2) :
    dot (force (Rim.energy c) y) v = powerDensity c v (y 2) := by
  rw [Rim.energy,Rim.sheet,force_eq _ _ _ _ hy]
  have h₀ : conormal (sheet c.R c.radius) y 0 = -d 1 (sheet c.R c.radius).h y :=
    ins_other 1 1 _ 0
  have h₁ : conormal (sheet c.R c.radius) y 1 = 1 := ins_self 1 1 _
  have h₂ : conormal (sheet c.R c.radius) y 2 = -d 2 (sheet c.R c.radius).h y :=
    ins_other 1 1 _ 1
  simp only [dot,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul,h₀,h₁,h₂,
    flat c.R c.radius y 1 (by decide),slope c.R c.radius y hy,powerDensity,Rim.gap]
  ring

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.root_square
#print axioms Kasumi.Impact.Atlas.Cylinder.root_derivative
#print axioms Kasumi.Impact.Atlas.Cylinder.work_derivative
#print axioms Kasumi.Impact.Atlas.Cylinder.power_primitive
#print axioms Kasumi.Impact.Atlas.Cylinder.work_formula
#print axioms Kasumi.Impact.Atlas.Cylinder.force_profile
