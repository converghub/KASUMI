import BuriedField

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
open EulerRay MovingPatch
open PhaseAffine (dot)
variable (D : ℝ) (b : ℝ → ℝ) (y : ℝ)

variable (w : Field) (t x : ℝ)
variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

theorem time_flux (l : Local w t x) (i : I) :
    Along (g L hL i) (time V) (fun z => value D b y w z x i) t
      (jets D b y w t x none i) := by
  apply flux_along _ rfl rfl
  · exact l.density.const_mul (j i)
  · exact hasDerivAt_const _ _
  intro k
  fin_cases k
  · exact l.normal.const_add D
  · exact (l.carried.const_add (b y)).add (l.amplitude.const_mul (s i))
  exact hasDerivAt_const _ _

theorem along_flux (l : Local w t x) (i : I) :
    Along (g L hL i) (normal (frame (planar D)) t) (fun z => value D b y w t z i) x
      (jets D b y w t x (some none) i) := by
  apply flux_along _ rfl rfl
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  intro k
  fin_cases k
  · exact l.longitudinal.const_add D
  · exact (l.transverse.const_add (b y)).add_const _
  exact hasDerivAt_const _ _

theorem cross_flux (hb : DifferentiableAt ℝ b y) (z : A) (i : I) :
    Along (g L hL i) ((frame (planar D)).tangent z) (fun l => across D b y w t x z l i) 0
      (jets D b y w t x (some (some z)) i) := by
  unfold jets
  rw [← same D b y w t x z]
  apply flux_along _ rfl rfl
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  intro k
  fin_cases k
  · exact hasDerivAt_const _ _
  · have hc : HasDerivAt (fun l => b (if z=0 then y else y+l))
        (if z=0 then 0 else deriv b y) 0 := by
      by_cases he : z=0
      · simp only [he,if_true]
        exact hasDerivAt_const _ _
      simp only [he,if_false]
      have h : HasDerivAt b (deriv b y) (y+(0:ℝ)) := by simpa using hb.hasDerivAt
      simpa using h.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add y)
    exact (hc.add_const _).add_const _
  exact hasDerivAt_const _ _

end Kasumi.Buried
#print axioms Kasumi.Buried.time_flux
#print axioms Kasumi.Buried.along_flux
#print axioms Kasumi.Buried.cross_flux
