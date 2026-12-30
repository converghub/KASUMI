import ImpactCylinderRimLens

/-! Fubini on a varying axial section. All axial densities use the actual
upstream and downstream mass, including the convention on the shock. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control

theorem axial_first (F : X → ℝ) (hi : Integrable F volume) :
    (∫ x, F x) = ∫ y : Vec, ∫ z : ℝ, F ![y 0,z,y 1,y 2] := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Slot => ℝ) 1).symm
  have ep : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Slot => ℝ) 1).symm _
  have hj := (ep.integrable_comp_emb e.measurableEmbedding).mpr hi
  rw [Measure.volume_eq_prod] at hj
  rw [← ep.integral_comp',Measure.volume_eq_prod,integral_prod_symm (fun p => F (e p)) hj]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun z => ?_)
  have he : e (z,y) = ![y 0,z,y 1,y 2] := by
    funext k
    fin_cases k <;> rfl
  exact congrArg F he

def axialDensity (r : Rig) (u : ℝ) :=
  if u ≤ 0 then Rail.density r false else Rail.density r true

theorem mass_section {L : ℝ} (hL : 0 < L) :
    (∫ u, (Ioo (-L) L).indicator (axialDensity r) u) =
    (Rail.density r false + Rail.density r true) * L := by
  let a := Rail.density r false
  let b := Rail.density r true
  have he : (Ioo (-L) L).indicator (axialDensity r) =
      (Ioc (-L) 0).indicator (fun _ => a) + (Ioo 0 L).indicator (fun _ => b) := by
    funext z
    simp only [axialDensity,Set.indicator,mem_Ioo,mem_Ioc,Pi.add_apply]
    by_cases hz : z ≤ 0
    · simp [hz,not_lt.mpr hz,hz.trans_lt hL,a]
    have h := not_le.mp hz
    simp [hz,h,show -L < z by linarith,b]
  have hi : Integrable ((Ioc (-L) 0).indicator (fun _ => a)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top))
  have hj : Integrable ((Ioo 0 L).indicator (fun _ => b)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const.mpr (Or.inr measure_Ioo_lt_top))
  rw [he]
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioo,setIntegral_const,setIntegral_const,
    Real.volume_real_Ioc,Real.volume_real_Ioo]
  simp [a,b,max_eq_left hL.le]
  ring

def sectionMoment (g : Lens) (c : Arc) (F : ℝ → ℝ) :=
  ∫ y, (Ioo (-2-c.R) 2).indicator (fun q => g.span q * F q) y

def sectionScale (r : Rig) (T a b : ℝ) (G : ℝ → ℝ) :=
  (b-a) * (∫ t, (Ioo 0 T).indicator G t) * (Rail.density r false + Rail.density r true)

variable (g : Lens) {T a b : ℝ}

theorem axial_slice {F G : ℝ → ℝ} {u : Scalar}
    (hu : ∀ x, u x = axialDensity r (x 1) * G (x 0) * F (x 2)) (y : Vec) :
    (∫ z, u ![y 0,z,y 1,y 2] * lensTest g c T a b ![y 0,z,y 1,y 2]) =
      (Ioo a b).indicator (fun _ => (1:ℝ)) (y 2) *
        ((Ioo 0 T).indicator G (y 0) * ((Rail.density r false + Rail.density r true) *
          (Ioo (-2-c.R) 2).indicator (fun t => g.span t * F t) (y 1))) := by
  by_cases h : y 0 ∈ Ioo 0 T ∧ y 1 ∈ Ioo (-2-c.R) 2 ∧ y 2 ∈ Ioo a b
  · obtain ⟨ht,hy,hz⟩ := h
    have he (z : ℝ) : u ![y 0,z,y 1,y 2] * lensTest g c T a b ![y 0,z,y 1,y 2] =
        (Ioo (-g.span (y 1)) (g.span (y 1))).indicator (axialDensity r) z * (G (y 0)*F (y 1)) := by
      classical
      rw [hu,lensTest,Control.unit,indicator_apply,lens_mem,indicator_apply]
      simp [ht.1,ht.2,hy.1,hy.2,hz.1,hz.2]
      split <;> ring
    simp only [he,integral_mul_const,mass_section r (g.positive _),
      indicator_of_mem hz,indicator_of_mem ht,indicator_of_mem hy]
    ring
  have he (z : ℝ) : ![y 0,z,y 1,y 2] ∉ cell (slab 0 T (lensWalls g c a b)) :=
    fun hm => h ⟨((lens_mem c g _).mp hm).1,((lens_mem c g _).mp hm).2.1,((lens_mem c g _).mp hm).2.2.1⟩
  simp only [lensTest,Control.unit,indicator_of_not_mem (he _),mul_zero,integral_zero]
  simp only [indicator_apply]
  split_ifs <;> first | tauto | simp

theorem section_integral {F G : ℝ → ℝ} {u : Scalar} (h : a < b)
    (hi : Nice u) (hu : ∀ x, u x = axialDensity r (x 1) * G (x 0) * F (x 2)) :
    (∫ x, u x * lensTest g c T a b x) =
      sectionScale r T a b G * sectionMoment g c F := by
  have hk : Integrable (fun x => u x * lensTest g c T a b x) volume :=
    volume_able hi (unit_nice _) (unit_compact (lens_compact _ _))
  rw [axial_first _ hk]
  simp only [axial_slice r c g hu]
  let B := fun y => (Rail.density r false + Rail.density r true) *
    (Ioo (-2-c.R) 2).indicator (fun t => g.span t * F t) y
  let A := (Ioo 0 T).indicator G
  let Z := (Ioo a b).indicator (fun _ => (1:ℝ))
  have he := separate Z (fun y => A (y 0)*B (y 1))
  rw [coordinates,show (∫ z, Z z) = b-a from open_length a b h] at he
  refine he.trans ?_
  simp only [A,B,integral_const_mul,sectionScale,sectionMoment]
  ring

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.axial_first
#print axioms Kasumi.Impact.Atlas.Cylinder.mass_section
#print axioms Kasumi.Impact.Atlas.Cylinder.axial_slice
#print axioms Kasumi.Impact.Atlas.Cylinder.section_integral
