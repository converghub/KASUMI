import FanTransverse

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
open intervalIntegral MovingPatch
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

def volume (t : ℝ) (F : Patch I V A → ℝ → ℝ → ℝ) :=
  span t*((∫ x in (0:ℝ)..core a p t, F (physical D B z (middle h α r)) t (r*x)) +
  (∫ x in core a p t..meet a p t, F (physical D B z (inlet h α r)) t (r*x)) +
  (∫ x in meet a p t..outer t, F (physical D B z (buffer a p α r)) t (r*x)) +
  (∫ x in outer t..2, F (physical D B z (outerLayer r)) t (r*x)))

def pressureVolume (a : Range) (p t : ℝ) := outer t+(p+3)*lag a t

theorem core_drag (ht : t ∈ Icc (0:ℝ) (window a)) (hr : r^2=1) :
    (∫ x in (0:ℝ)..core a p t, MovingPatch.drag (physical D B z (middle h α r)) t (r*x)) =
    core a p t * (4*p*thin t^2) := by
  have he : EqOn (fun x => MovingPatch.drag (physical D B z (middle h α r)) t (r*x))
       (fun _ => 4*p*thin t^2) (uIcc (0:ℝ) (core a p t)) := by
    rw [uIcc_of_le (Buried.partition h ht).1.le]
    intro x hx
    have hv : 0 ≤ r*(r*x) := by rw [←mul_assoc,←sq,hr,one_mul];exact hx.1
    dsimp only
    rw [actual_rate _ _ _ _ _ _ (middle_scale h ht α r)
      (middle_local h ht α r hr _ hv)]
    simp [pressure,middle,lift,Buried.middle,Buried.quiet]
    ring
  rw [integral_congr he,integral_const,smul_eq_mul,sub_zero]

include ht hr in
theorem drag_area :
    volume h D B z α r t MovingPatch.drag =
      4*thin t*pressureVolume a p t+12 := by
  have h₁ := fun y => actual_rate D B z _ _ _ (inlet_scale h ht α r) (inlet_local h ht α r hr y)
  have h₂ := fun y => actual_rate D B z _ _ _ (buffer_scale ht α r p) (buffer_local h ht α r hr y)
  have h₃ := fun y => actual_rate D B z _ _ _ (outer_scale ht r) (outer_local ht r hr y)
  rw [volume,core_drag h D B z α r ht hr]
  simp only [h₁,h₂,h₃]
  simp only [pressure,inlet,buffer,outerLayer,still,lift,
    Buried.inlet,Buried.buffer,Buried.ambient,Buried.quiet,integral_const,smul_eq_mul]
  have hb : 2-outer t = span t := by unfold outer span; ring
  rw [hb,pressureVolume]
  linear_combination (4*thin t*((p-1)*core a p t+outer t)+12*(span t*thin t+1))*
    span_reciprocal ht.1 + 4*thin t*(Buried.inside h t).2

include ht in
theorem work_area :
    volume h D B z α r t (MovingPatch.work (g L hL) (frame (planar D))) =
      (outer t+2*span t)*(∑ i,L i)-4*thin t*pressureVolume a p t-8 := by
  have hw (w : Field) (x : ℝ) :
      MovingPatch.work (g L hL) (frame (planar D)) (physical D B z w) t x =
      ((∑ i,L i)-4*pressure w t)*(w.base.ux t x+thin t) :=
    reversible_density D B z w t x L hL
  simp only [volume,hw,pressure,inlet,middle,buffer,outerLayer,still,lift,
    Buried.inlet,Buried.middle,Buried.buffer,Buried.ambient,Buried.quiet,integral_const,
    smul_eq_mul]
  have hb : 2-outer t = span t := by unfold outer span; ring
  rw [hb,pressureVolume]
  linear_combination ((outer t+2*span t)*(∑ i,L i)-4*thin t*((p-1)*core a p t+outer t)-
    8*(span t*thin t+1))*span_reciprocal ht.1 - 4*thin t*(Buried.inside h t).2

end Kasumi.Fan
#print axioms Kasumi.Fan.core_drag
#print axioms Kasumi.Fan.drag_area
#print axioms Kasumi.Fan.work_area
