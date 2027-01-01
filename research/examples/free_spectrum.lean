import free_launch

/-! The three independent coefficients of the volume polynomial can
be read at three positive times. The test does not require the velocity
gradient to be diagonalizable or symmetric. -/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled hiding elastic

theorem volume_polynomial (A : Mat) (t : ℝ) :
    jac (eye + t • A) = 1 + t * trace A + t^2 * minorSum A + t^3 * jac A := by
  simp [jac,Matrix.det_fin_three,eye,trace,Fin.sum_univ_three,minorSum]
  ring

theorem spectrum_three {A : Mat} {c T : ℝ} (hT : 0 < T)
    (ha : jac (eye + T • A) = dilation c T ^ 3)
    (hb : jac (eye + (T/2) • A) = dilation c (T/2) ^ 3)
    (hc : jac (eye + (T/3) • A) = dilation c (T/3) ^ 3) : Spectrum A c := by
  rw [volume_polynomial,dilation] at ha hb hc
  refine ⟨mul_left_cancel₀ hT.ne' ?_,mul_left_cancel₀ (pow_ne_zero 2 hT.ne') ?_,
    mul_left_cancel₀ (pow_ne_zero 3 hT.ne') ?_⟩ <;> linarith only [ha,hb,hc]

theorem spectrum_jac {A : Mat} {c : ℝ} (h : Spectrum A c) (t : ℝ) :
    jac (eye + t • A) = dilation c t ^ 3 := by
  rw [volume_polynomial,h.1,h.2.1,h.2.2,dilation]
  ring

/-- Two successive shears are permitted by the volume condition.
The independent solid condition may restrict these off-diagonal entries. -/
theorem spectrum_triangular (c u v w : ℝ) :
    Spectrum ![![c,u,v],![0,c,w],![0,0,c]] c := by
  simp [Spectrum,trace,Fin.sum_univ_three,minorSum,jac,Matrix.det_fin_three]
  constructor
  · ring
  · constructor <;> ring

end Kasumi.FreeBoundary
end
#print axioms Kasumi.FreeBoundary.volume_polynomial
#print axioms Kasumi.FreeBoundary.spectrum_three
#print axioms Kasumi.FreeBoundary.spectrum_jac
#print axioms Kasumi.FreeBoundary.spectrum_triangular
