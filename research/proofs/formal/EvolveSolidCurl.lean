import EvolveSolid

/-! Temporal transport and positive determinant cannot replace spatial
compatibility. A unit-determinant shear at rest fails even locally. -/
noncomputable section
namespace Kasumi.Evolve.Solid
open Coupled Filter
open scoped Topology

/-- Each row is a closed one-form in the material coordinates. -/
theorem compatibility {χ : Field} {t : ℝ} {a : Vec}
    (h : ContDiffAt ℝ 2 (χ t) a) (i j k : Axis) :
    fderiv ℝ (fun b => gradient χ t b i j) a (Pi.single k 1) =
      fderiv ℝ (fun b => gradient χ t b i k) a (Pi.single j 1) := by
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hm (r s : Axis) :
      fderiv ℝ (fun b => gradient χ t b i r) a (Pi.single s 1) =
        fderiv ℝ (fderiv ℝ (χ t)) a (Pi.single s 1) (Pi.single r 1) i := by
    have hu := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single r 1 : Vec) a)
    have hi := (hasFDerivAt_apply (𝕜 := ℝ) i (fderiv ℝ (χ t) a (Pi.single r 1))).comp
      (f := fun b => fderiv ℝ (χ t) b (Pi.single r 1)) a hu
    simp only [Function.comp_apply,Function.comp_def] at hi
    unfold gradient
    rw [hi.fderiv]
    simp
  rw [hm,hm,h.isSymmSndFDerivAt (by simp) (Pi.single k 1) (Pi.single j 1)]

def twisted (a : Vec) : Mat := shearMap (a 2)

theorem twisted_transport (a : Vec) (t : ℝ) :
    jac (twisted a) = 1 ∧
      ∀ i j, HasDerivAt (fun _ => twisted a i j) (stretch 0 (twisted a) i j) t := by
  refine ⟨shear_volume _,fun i j => ?_⟩
  simpa [stretch] using hasDerivAt_const t (twisted a i j)

/-- No smooth motion has this prescribed gradient in any neighborhood,
even at a single time. Coordinates are indexed from zero. -/
theorem twisted_impossible (a : Vec) (t : ℝ) :
    ¬ ∃ χ : Field, ContDiffAt ℝ 2 (χ t) a ∧ gradient χ t =ᶠ[𝓝 a] twisted := by
  rintro ⟨χ,h,hg⟩
  have h1 : (fun b => gradient χ t b 0 1) =ᶠ[𝓝 a] (fun b => b 2) := by
    filter_upwards [hg] with b hb
    rw [hb]
    simp +decide [twisted,shearMap,shearGrad,eye]
  have h2 : (fun b => gradient χ t b 0 2) =ᶠ[𝓝 a] (fun _ => (0 : ℝ)) := by
    filter_upwards [hg] with b hb
    rw [hb]
    simp +decide [twisted,shearMap,shearGrad,eye]
  have he := compatibility (χ := χ) (t := t) h 0 1 2
  rw [h1.fderiv_eq,h2.fderiv_eq,(hasFDerivAt_apply (𝕜 := ℝ) 2 a).fderiv,
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) a).fderiv] at he
  simp at he

end Kasumi.Evolve.Solid
#print axioms Kasumi.Evolve.Solid.compatibility
#print axioms Kasumi.Evolve.Solid.twisted_transport
#print axioms Kasumi.Evolve.Solid.twisted_impossible
