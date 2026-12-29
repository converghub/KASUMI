import ImpactPlateMotion

/-! Eulerian states evaluated on the actual material trajectories.
The state switch uses the spatial front, while differentiation of the
motion is local on either side in material coordinates. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled

theorem plate_kinematics (d : Setup) (a : Solid.Material) (v D A t : ℝ) (Y : Vec)
    (h : Y 0 ≠ D + a.c * (t-A)) (b : Bool) :
    let z := plateChart b t (plateMotion d a v D A t Y)
    let B := plate d a (if Y 0 ≤ D + a.c * (t-A) then v else 0) b
    HasDerivAt (fun s => plateMotion d a v D A s Y) (B.v z) t ∧
    ∃ L : Vec →L[ℝ] Vec, HasFDerivAt (plateMotion d a v D A t) L Y ∧
      ∀ i j, L (Pi.single j 1) i = B.F z i j := by
  let u := if Y 0 ≤ D + a.c * (t-A) then v else 0
  let L := plateLinear (Solid.stretchRatio a u) (accumulated d t)
  have he := plate_local_motion d a v D A t Y h
  have ht : ContinuousAt (fun r : ℝ => (r,Y)) t := by fun_prop
  have hy : ContinuousAt (fun Z : Vec => (t,Z)) Y := by fun_prop
  refine ⟨?_,L,?_,plate_linear_entries _ _⟩
  · simp only [plate,plate_chart_y]
    exact (plate_branch_velocity d a u D A t Y).congr_of_eventuallyEq (he.comp_tendsto ht)
  · have hd : HasFDerivAt (plateBranch d a u D A t) L Y :=
      L.hasFDerivAt.add_const (axial (D - Solid.stretchRatio a u * D + u * (t-A)) 0)
    exact hd.congr_of_eventuallyEq (he.comp_tendsto hy)

theorem plate_eulerian (d : Setup) (a : Solid.Material) {v : ℝ} (hv : v < a.c)
    (D A t : ℝ) (Y : Vec) (h : Y 0 ≠ D + a.c * (t-A)) (b : Bool) :
    let x := plateMotion d a v D A t Y
    let z := plateChart b t x
    let B := plate d a (if x 0 ≤ D + a.c * (t-A) then v else 0) b
    Equations B z 0 0 ∧ 0 < jac (B.F z) ∧ B.ρ z * jac (B.F z) = a.ρ ∧
    HasDerivAt (fun s => plateMotion d a v D A s Y) (B.v z) t ∧
    ∃ L : Vec →L[ℝ] Vec, HasFDerivAt (plateMotion d a v D A t) L Y ∧
      ∀ i j, L (Pi.single j 1) i = B.F z i j := by
  intro x z
  have side : x 0 ≤ D + a.c * (t-A) ↔ Y 0 ≤ D + a.c * (t-A) :=
    plate_motion_order d a hv D A t Y
  have hu : (if Y 0 ≤ D + a.c * (t-A) then v else 0) < a.c := by
    split
    · exact hv
    · exact a.speed
  simp only [side]
  have hm := plate_mass d a hu b z
  exact ⟨plate_equations d a hu b z,hm.1,hm.2,plate_kinematics d a v D A t Y h b⟩

theorem plate_swept_mass (d : Setup) (a : Solid.Material) {v : ℝ} (hv : v < a.c)
    (b : Bool) (z : X) :
    (a.c - v) * (plate d a v b).ρ z = Solid.impedance a :=
  Solid.swept_mass a hv z

theorem plate_thermal_jump (d : Setup) (a : Solid.Material) {v : ℝ} (hv : v < a.c)
    (b : Bool) (z : X) :
    (plate d a 0 b).θ z = (plate d a v b).θ z ∧
    (a.c-v) * (plate d a v b).ρ z * ((plate d a v b).e z - (plate d a 0 b).e z) = a.p*v := by
  refine ⟨rfl,?_⟩
  have hw := Solid.thermal_work a hv z
  have e : Solid.caloric a (Solid.stretchRatio a 0) = a.e := by
    simp [Solid.caloric,Solid.stretchRatio]
  simp only [plate,e,add_sub_add_right_eq_sub]
  exact hw

/-- The transverse boundary supplies mechanical power to the plate.
The corresponding transverse mass and conductive heat currents vanish. -/
theorem plate_transverse (d : Setup) (a : Solid.Material) (v : ℝ) (b : Bool) (z : X) :
    mass (plate d a v b) 2 z = 0 ∧ thermal (plate d a v b) 2 z = 0 ∧
    total (plate d a v b) 2 z = -stress (plate d a v b) z 2 1 * (d.rate * y b z) := by
  let B := plate d a v b
  have hm : mass B 2 z = 0 := mul_zero _
  have ht : thermal B 2 z = 0 := by
    change mass B 2 z * B.e z + 0 = 0
    rw [hm,zero_mul,add_zero]
  have hs : stress B z 0 1 = 0 := by
    rw [stress,show grad B z = _ from plate_grad d a v b z]
    simp only [B,plate,Solid.symmetric a _ 0 1,distortion_normal,Solid.uniaxial_stress]
    simp +decide [sym,eye]
  refine ⟨hm,ht,?_⟩
  rw [total_formula,hm,ht,Fin.sum_univ_three]
  change 0 + 0 * _ - (stress B z 0 1 * v + stress B z 1 1 * 0 +
    stress B z 2 1 * (d.rate * y b z)) = _
  rw [hs]
  ring

/-- The same power per unit volume splits into the increasing thermal
and elastic energies, with the full nonlinear elastic response. -/
theorem plate_shear_power (d : Setup) (a : Solid.Material) (v : ℝ) (b : Bool) (z : X) :
    let B := plate d a v b
    HasDerivAt (fun t => let x : X := ![t,z 1,z 2,z 3]
      B.ρ x * (B.e x + B.W (B.F x))) (stress B z 2 1 * d.rate) (z 0) := by
  have h : HasDerivAt (accumulated d) d.rate (z 0) := by
    simpa only [one_mul] using (((hasDerivAt_id' (z 0)).sub_const d.start).mul_const d.rate)
  have hr := (((hasDerivAt_id' (z 0)).sub_const d.start).const_mul
    (solidRate d)).const_add (Solid.caloric a (Solid.stretchRatio a v))
  have hw := ((((h.pow 2).const_mul 2).add (h.pow 4)).const_mul (a.c^2/4)).const_add (v^2/2)
  dsimp only
  simp only [plate_stored,plate_traction]
  convert (hr.add hw).const_mul (a.ρ / Solid.stretchRatio a v) using 1
  simp [solidRate]
  ring

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.plate_kinematics
#print axioms Kasumi.Impact.Film.plate_eulerian
#print axioms Kasumi.Impact.Film.plate_swept_mass
#print axioms Kasumi.Impact.Film.plate_thermal_jump
#print axioms Kasumi.Impact.Film.plate_transverse
#print axioms Kasumi.Impact.Film.plate_shear_power
