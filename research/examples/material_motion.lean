import material_pulse

/-! Exact time and space derivatives and all three momentum components
of the solid pulse. The tractions come from the original stored energy. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material.Pulse
open Coupled hiding elastic
open Real

theorem cut_rate (z : ℝ) : HasDerivAt cut (cutD z) z := by
  have h := ((hasDerivAt_id' z).add_const 1).pow 2
  refine ((h.const_sub 1).pow 2).congr_deriv ?_
  unfold cutD
  ring

theorem cut_second (z : ℝ) : HasDerivAt cutD (cutDD z) z := by
  have h := (hasDerivAt_id' z).add_const 1
  refine ((h.const_mul (-4)).mul ((h.pow 2).const_sub 1)).congr_deriv ?_
  unfold cutDD
  ring

theorem mode_rate (n z : ℝ) : HasDerivAt (mode n) (modeD n z) z := by
  have h := ((hasDerivAt_id' z).add_const 1).const_mul n
  refine ((cut_rate z).mul h.cos).congr_deriv ?_
  unfold modeD
  ring

theorem mode_second (n z : ℝ) : HasDerivAt (modeD n) (modeDD n z) z := by
  have h := ((hasDerivAt_id' z).add_const 1).const_mul n
  refine (((cut_second z).mul h.cos).sub
    (((cut_rate z).const_mul n).mul h.sin)).congr_deriv ?_
  unfold modeDD remD mode
  ring

theorem gain_rate (n t : ℝ) : HasDerivAt (gain n) (gainD n t) t := by
  have h := (((hasDerivAt_id' t).sub_const 1).const_mul n).exp
  refine ((((hasDerivAt_id' t).pow 2).mul h).div_const (n^2)).congr_deriv ?_
  unfold gainD env
  ring

theorem gain_second (n t : ℝ) : HasDerivAt (gainD n) (gainDD n t) t := by
  have h := hasDerivAt_id' t
  have he := ((h.sub_const 1).const_mul n).exp
  refine ((((h.const_mul 2).add ((h.pow 2).const_mul n)).mul he).div_const (n^2)).congr_deriv ?_
  unfold gainDD env
  ring

theorem time_kinematic (n t z : ℝ) :
    HasDerivAt (fun r => shift n r z) (speed n t z) t :=
  (gain_rate n t).mul_const (mode n z)

theorem time_accel (n t z : ℝ) :
    HasDerivAt (fun r => speed n r z) (accel n t z) t :=
  (gain_second n t).mul_const (mode n z)

theorem space_slope (n t z : ℝ) :
    HasDerivAt (shift n t) (slope n t z) z :=
  (mode_rate n z).const_mul (gain n t)

theorem space_curve (n t z : ℝ) :
    HasDerivAt (slope n t) (curve n t z) z :=
  (mode_second n z).const_mul (gain n t)

def traction (n t z : ℝ) : Vec :=
  fun i => first (2/3) 1 (axial 6 1 (slope n t z)) i 2

theorem traction_value (n t z : ℝ) :
    traction n t z = ![0,8/9*(slope n t z)^3 - 128/9*slope n t z,
      8/9*(slope n t z)^2 - 283/18] := by
  unfold traction
  rw [axial_traction (by norm_num : (0:ℝ) < 6) one_pos]
  funext i
  fin_cases i <;> simp <;> ring

theorem momentum (n t z : ℝ) : ∀ i : Axis,
    HasDerivAt (fun r => traction n t r i) ((![0,128/9 * accel n t z,0] : Vec) i -
      (![0,forceY n t z,forceZ n t z] : Vec) i) z := by
  intro i
  simp only [traction_value]
  have hd := space_curve n t z
  fin_cases i
  · exact (hasDerivAt_const z (0:ℝ)).congr_deriv (show 0 = (0:ℝ)-0 by ring)
  · refine ((((hd.pow 3).const_mul (8/9)).sub (hd.const_mul (128/9)))).congr_deriv ?_
    change _ = (128/9 : ℝ)*accel n t z - forceY n t z
    unfold forceY
    ring
  · refine (((hd.pow 2).const_mul (8/9)).sub_const (283/18)).congr_deriv ?_
    change _ = 0 - forceZ n t z
    unfold forceZ
    ring

theorem initial (n z : ℝ) :
    shift n 0 z = 0 ∧ speed n 0 z = 0 ∧ slope n 0 z = 0 := by
  simp [shift,speed,slope,gain,gainD]

theorem boundary (n t z : ℝ) (hz : z = -2 ∨ z = 0) :
    shift n t z = 0 ∧ speed n t z = 0 ∧ slope n t z = 0 := by
  rcases hz with rfl | rfl <;> norm_num [shift,speed,slope,mode,modeD,cut,cutD]

end Kasumi.FreeBoundary.Material.Pulse
end
#print axioms Kasumi.FreeBoundary.Material.Pulse.cut_rate
#print axioms Kasumi.FreeBoundary.Material.Pulse.cut_second
#print axioms Kasumi.FreeBoundary.Material.Pulse.mode_rate
#print axioms Kasumi.FreeBoundary.Material.Pulse.mode_second
#print axioms Kasumi.FreeBoundary.Material.Pulse.gain_rate
#print axioms Kasumi.FreeBoundary.Material.Pulse.gain_second
#print axioms Kasumi.FreeBoundary.Material.Pulse.time_kinematic
#print axioms Kasumi.FreeBoundary.Material.Pulse.time_accel
#print axioms Kasumi.FreeBoundary.Material.Pulse.space_slope
#print axioms Kasumi.FreeBoundary.Material.Pulse.space_curve
#print axioms Kasumi.FreeBoundary.Material.Pulse.traction_value
#print axioms Kasumi.FreeBoundary.Material.Pulse.momentum
#print axioms Kasumi.FreeBoundary.Material.Pulse.initial
#print axioms Kasumi.FreeBoundary.Material.Pulse.boundary
