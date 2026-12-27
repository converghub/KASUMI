import FanField

noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord
open EulerRay MovingPatch
open PhaseAffine (dot)
variable (D B z : ℝ) (w : Field) (t x : ℝ)
variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

theorem time_flux (l : Local w t x) (i : I) :
    Along (g L hL i) (time V) (fun y => value D B z w y x i) t
      (jets D B z w t x none i) := by
  apply flux_along _ rfl rfl
  · convert ((l.base.density.mul (Buried.density_change l.allowed)).const_mul (j i)) using 1
    simp only [value,state,density]
    ring
  · convert (((Buried.density_change l.allowed).const_mul w.base.p).const_mul (j i)) using 1
    simp only [value,state,pressure]
    ring
  intro k
  fin_cases k
  · exact l.base.normal.const_add D
  · exact (l.slip_dt.const_mul (s i)).const_add B
  exact (l.base.carried.const_add z).mul (Buried.density_change l.allowed)

theorem along_flux (l : Local w t x) (i : I) :
    Along (g L hL i) (normal (frame (planar D)) t) (fun y => value D B z w t y i) x
      (jets D B z w t x (some none) i) := by
  apply flux_along _ rfl rfl
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  intro k
  fin_cases k
  · exact l.base.longitudinal.const_add D
  · exact (l.slip_dx.const_mul (s i)).const_add B
  exact (l.base.transverse.const_add z).mul_const _

theorem cross_flux (d : A) (i : I) :
    Along (g L hL i) ((frame (planar D)).tangent d) (fun l => across D B z w t x d l i) 0
      (jets D B z w t x (some (some d)) i) := by
  unfold jets
  rw [←same D B z w t x d]
  apply flux_along _ rfl rfl
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  intro k
  fin_cases k
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  by_cases he : d=0
  · simp only [across,value,state,crossRate,Matrix.cons_val_two,he,if_true]
    exact hasDerivAt_const _ _
  simp only [across,value,state,crossRate,Matrix.cons_val_two,he,if_false]
  simpa using ((((hasDerivAt_id' (0:ℝ)).const_add z).add_const (w.base.v t x)).mul_const (thin t))

end Kasumi.Fan
#print axioms Kasumi.Fan.time_flux
#print axioms Kasumi.Fan.along_flux
#print axioms Kasumi.Fan.cross_flux
