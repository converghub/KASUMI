import ImpactAppMaterialBounds

/-! Two interpenetrating components see the solid branch at every time and every span coordinate. The missing heat and the work trade at exposure 2 T R, without a tilt or acoustic factor. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.AppMaterial
open Coupled MeasureTheory Set PhaseAffine Control

open Stability

variable {r : Rig} {c : Rim.Arc} {L T : ℝ}

def footprint (c : Rim.Arc) (T : ℝ) : Set Vec :=
  Set.pi univ ![Ioo 0 T,Ioo 1 2,Ioo (-(c.R/2)) (c.R/2)]

theorem footprint_iff (y : Vec) :
    y ∈ footprint c T ↔
      0 < y 0 ∧ y 0 < T ∧ 1 < y 1 ∧ y 1 < 2 ∧ |y 2| < c.R/2 := by
  simp +decide [footprint,Set.mem_pi,Fin.forall_fin_succ,and_assoc,abs_lt]

theorem footprint_volume (c : Rim.Arc) (hT : 0 < T) :
    volume.real (footprint c T) = T*c.R := by
  have he : c.R/2 - -(c.R/2) = c.R := by ring
  simp [Measure.real,footprint,volume_pi_pi,Fin.prod_univ_three,Real.volume_Ioo,he,
    ENNReal.toReal_ofReal hT.le,ENNReal.toReal_ofReal c.radius.le]
  left
  ring

theorem cut (r : Rig) (c : Rim.Arc) (T : ℝ) (hL : 0 < L) (y : Vec) :
    1 < face (Curved.shock r.D) y 2 ∧
      face (Curved.shock r.D) y ∈ cell (slab 0 T (tracking r c L)) ↔
      y ∈ footprint c T := by
  rw [geometry,Curved.shock_face,footprint_iff]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    sub_self,abs_zero,hL,true_and]
  constructor
  · rintro ⟨hy,h₀,h₁,_,h₂,h₃⟩
    exact ⟨h₀,h₁,hy,h₂,h₃⟩
  rintro ⟨h₀,h₁,hy,h₂,h₃⟩
  exact ⟨hy,h₀,h₁,by linarith [c.radius],h₂,h₃⟩

theorem solid_exposure (r : Rig) (c : Rim.Arc) (hT : 0 < T) (hL : 0 < L) :
    exposure r (Control.unit (slab 0 T (tracking r c L))) = 2*T*c.R := by
  let φ := Control.unit (slab 0 T (tracking r c L))
  let g := Curved.shock r.D
  have hm : MeasurableSet (footprint c T) := by
    unfold footprint
    apply MeasurableSet.pi (Set.countable_univ)
    intro i _
    fin_cases i <;> exact measurableSet_Ioo
  have he : (fun y => (if 1 < face g y 2 then 2 else 0) * φ (face g y)) =
      (footprint c T).indicator (fun _ => (2:ℝ)) := by
    funext y
    by_cases hy : 1 < face g y 2 <;>
      by_cases hw : face g y ∈ cell (slab 0 T (tracking r c L))
    · rw [indicator_of_mem ((cut r c T hL y).mp ⟨hy,hw⟩),if_pos hy]
      simp only [φ,Control.unit,indicator_of_mem hw,mul_one]
    · have hn : y ∉ footprint c T := fun hh => hw (((cut r c T hL y).mpr hh).2)
      rw [indicator_of_not_mem hn]
      simp only [φ,Control.unit,indicator_of_not_mem hw,mul_zero]
    all_goals
      have hn : y ∉ footprint c T := fun hh => hy (((cut r c T hL y).mpr hh).1)
      rw [indicator_of_not_mem hn,if_neg hy,zero_mul]
  rw [exposure,area,he,integral_indicator hm,setIntegral_const,footprint_volume c hT,smul_eq_mul]
  ring

end Kasumi.Impact.Atlas.Rail.AppMaterial
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.footprint_iff
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.footprint_volume
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.cut
#print axioms Kasumi.Impact.Atlas.Rail.AppMaterial.solid_exposure
