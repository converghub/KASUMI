import ImpactDiffuseFrontPrincipal
import ImpactDiffuseFrontActual

/-!
Differentiating the constitutive law on the axial manifold. Temperature, tangent stiffness,
and energy rate are computed under local material agreement alone.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
open Interface (Caloric)
open Interface.Germ (Agrees)
open CrystalStability (vectorLine vector_zero vector_derivative affine_rate dot_derivative)
open Flow (Qty)
variable (D : Regime) {u : Caloric} (h v : Vec) (s S : ℝ) (a b : Vec) (c : ℝ)

def normalStiffness := D.k + 2*D.A/(h 0)^3

def acoustic (i : Axis) := if i = 0 then normalStiffness D h else D.k

theorem normal_positive (hp : 0 < h 0) : 0 < normalStiffness D h :=
  add_pos D.k_pos (div_pos (mul_pos (by norm_num) D.A_pos) (by positivity))

theorem transverse_lower (hp : 0 < h 0) : D.k < normalStiffness D h :=
  lt_add_of_pos_right _ (div_pos (mul_pos (by norm_num) D.A_pos) (by positivity))

theorem neighborhood_positive (hp : 0 < h 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < vectorLine h a t 0 :=
  (vector_derivative h a 0).continuousAt.eventually
    (eventually_gt_nhds (show 0 < vectorLine h a 0 0 by rwa [vector_zero]))

theorem load_rate (hp : 0 < h 0) (hg : Agrees (caloric D) u (h 0) s) :
    HasDerivAt (fun t => loadX u (vectorLine h a t) (s+t*c))
      (-(2*D.A/(h 0)^3)*(a 0)) 0 := by
  have hd : HasDerivAt (fun t => D.A/(vectorLine h a t 0)^2)
      (-(2*D.A/(h 0)^3)*(a 0)) 0 := by
    apply ((hasDerivAt_const _ _).div ((vector_derivative h a 0).pow 2)
      (by rw [vector_zero]; positivity)).congr_deriv
    norm_num [vector_zero]
    field_simp
    ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [neighborhood_positive h a hp,Interface.Germ.line_germ hg (a 0) c] with t ht he
  exact trace_pressure D _ ht he

theorem force_rate (hp : 0 < h 0) (hg : Agrees (caloric D) u (h 0) s) (i : Axis) :
    HasDerivAt (fun t => forceX D u (vectorLine h a t) (s+t*c) i)
      (acoustic D h i * a i) 0 := by
  apply (((vector_derivative h a i).const_mul D.k).sub
    ((load_rate D h s a c hp hg).mul_const (ν i))).congr_deriv
  fin_cases i <;> simp +decide [acoustic,ν,normalStiffness]
  ring

theorem caloric_rate (hp : 0 < h 0) (hg : Agrees (caloric D) u (h 0) s) :
    HasDerivAt (fun t => u.U (vectorLine h a t 0) (s+t*c))
      (-loadX u h s * a 0 + D.B * Real.exp s * c) 0 := by
  have hd := (vector_derivative h a 0).inv (by rw [vector_zero]; exact hp.ne')
  rw [trace_pressure D _ hp hg]
  apply HasDerivAt.congr_of_eventuallyEq (f:=fun t =>
    D.A * (vectorLine h a t 0)⁻¹ + D.B*Real.exp (s+t*c))
  · apply ((hd.const_mul D.A).add (((affine_rate s c 0).exp).const_mul D.B)).congr_deriv
    simp only [vector_zero,zero_mul,add_zero]
    ring
  filter_upwards [Interface.Germ.line_germ hg (a 0) c] with t he
  exact (Interface.Germ.agrees_value he).trans (chart D _ _)

theorem force_work :
    dot (forceX D u h s) a = D.k*dot h a - loadX u h s*a 0 := by
  simp [dot,forceX,ν,Fin.sum_univ_three]
  ring

theorem stored_rate :
    HasDerivAt (fun t => D.k*(dot (vectorLine h a t) (vectorLine h a t)+2)/2)
      (D.k*dot h a) 0 := by
  have ht := dot_derivative (vector_derivative h a) (vector_derivative h a)
  apply (((ht.add_const 2).const_mul D.k).div_const 2).congr_deriv
  rw [vector_zero,show dot a h = dot h a by simp [dot,mul_comm]]
  ring

theorem total_rate (hp : 0 < h 0) (hg : Agrees (caloric D) u (h 0) s) :
    HasDerivAt (fun t => totalX D u (vectorLine h a t) (vectorLine v b t) (s+t*c))
      (dot (forceX D u h s) a + D.B*Real.exp s*c + dot v b) 0 := by
  apply (((caloric_rate D h s a c hp hg).add (stored_rate D h a)).add
    (CrystalStability.kinetic_derivative v b)).congr_deriv
  rw [force_work]
  ring

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.normal_positive
#print axioms Kasumi.Impact.Atlas.DiffuseFront.transverse_lower
#print axioms Kasumi.Impact.Atlas.DiffuseFront.neighborhood_positive
#print axioms Kasumi.Impact.Atlas.DiffuseFront.load_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.force_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.caloric_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.force_work
#print axioms Kasumi.Impact.Atlas.DiffuseFront.stored_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.total_rate
