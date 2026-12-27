import BuriedFront

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D r c : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)
open FrontHeat (Admissible RH revBoth shockBoth)
open NormalTrace (u)

include h
theorem rate_pos : 0 < rate p :=
  div_pos (sq_pos_of_pos (sub_pos.mpr (strong h))) (by linarith only [strong h])

theorem rate_form : rate p = p-5+16/(p+3) := by
  have hp := positive h
  unfold rate
  field_simp
  ring

theorem normal_mach_sq : (1+speed p)^2 * upstream p/(2*1) = (3*p+1)/4 := by
  have hu := sub_pos.mpr (strong h)
  have hp := positive h
  unfold speed upstream
  field_simp
  ring

include hr
theorem heat_through :
    shockBoth (g L hL i) (inward r) (wave D r p) (pre h D r c i) (post h D c i) =
      j i*rate p/2 := by
  rw [SlipHeat.quadratic rfl (front_ok h D r c hr L hL i) (pressure_rise ..),
    arriving h D r c hr]
  simp only [pre,post,state,rate,compressed,upstream]
  have hm := sub_pos.mpr (strong h)
  have hp := positive h
  have hj := SlipShock.j_pos i
  field_simp
  ring

theorem work_through :
    revBoth (g L hL i) (inward r) (wave D r p) (pre h D r c i) (post h D c i) =
      j i*(p+1)/2-L i-j i*rate p/2 := by
  have hz := (FrontHeat.splitBoth (.inl (front_ok h D r c hr L hL i))).1
  rw [heat_through h D r c hr,FrontHeat.flux,FrontHeat.flux,ahead h D r c hr,behind] at hz
  norm_num [pre,post,state,FrontHeat.U,g] at hz ⊢
  linear_combination -hz + j i/2*speed_eq h

end Kasumi.Buried
#print axioms Kasumi.Buried.rate_pos
#print axioms Kasumi.Buried.rate_form
#print axioms Kasumi.Buried.normal_mach_sq
#print axioms Kasumi.Buried.heat_through
#print axioms Kasumi.Buried.work_through
