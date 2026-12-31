import ImpactCylinderRimRadius

/-! The admissible packets fill an open subset of ℝ⁴. A strict upper
bound on the capillary pressure gap is preserved in the construction. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

structure Aperture (c d : Arc) (h L : ℝ) : Prop where
  lower : 2*h < c.R
  upper : c.R < d.R
  headroom : Rim.gap c < L

structure AdmissibleData (d : Arc) (T h L : ℝ) (x : Quartet) : Prop where
  side : 0 < x 3
  main : x 3 < x 2
  lower : 2*h < recoveredRadius h x
  upper : recoveredRadius h x < d.R
  headroom : x 2 < 4*T*L*h

variable {c d : Arc} {T h L : ℝ} {x : Quartet}

theorem data_of_aperture (hh : 0 < h) (hT : 0 < T) (hc : Aperture c d h L) :
    AdmissibleData d T h L (packet c v T h) := by
  have hr : h ≤ c.R/2 := by linarith [hc.lower]
  obtain ⟨hu,hl⟩ := aperture_gains hh hr hT
  have he : recoveredRadius h (packet c v T h) = c.R :=
    congrFun (extracted_parameters v hh hr hT) 0
  refine ⟨hu,hl,he.symm ▸ hc.lower,he.symm ▸ hc.upper,?_⟩
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc.headroom (by positivity :
    0 < 4*T)) hh

theorem offset_root {A B : ℝ} (hh : 0 < h) (hb : 0 < B) (ha : B < A)
    (he : c.R = h*(A^2+B^2)/(2*A*B)) :
    c.R - root c h = h*B/A := by
  have ha' := hb.trans ha
  have hk : h*B/A ≤ c.R := by
    rw [he,div_le_div_iff₀ ha' (by positivity)]
    nlinarith only [mul_nonneg (mul_pos hh ha').le (sub_nonneg.mpr (sq_lt_sq₀ hb.le ha'.le |>.mpr ha).le)]
  have hz : c.R^2 - h^2 = (c.R - h*B/A)^2 := by
    rw [he]
    field_simp
    ring
  rw [root,hz,Real.sqrt_sq (sub_nonneg.mpr hk),sub_sub_cancel]

theorem aperture_of_data (hh : 0 < h) (hT : 0 < T) (hx : AdmissibleData d T h L x) :
    ∃ c v, Aperture c d h L ∧ packet c v T h = x := by
  have hb := hx.side
  have ha := hb.trans hx.main
  have hR : 0 < recoveredRadius h x := (by positivity : 0 < 2*h).trans hx.lower
  have hσ : 0 < recoveredTension T x := by unfold recoveredTension; positivity
  let g : Arc := ⟨_,_,hR,hσ⟩
  have hA : direct g T h = x 2 := by
    simp only [direct,Rim.gap,g,recoveredTension,recoveredRadius]
    have hr : 0 < (x 2)^2 + (x 3)^2 := by positivity
    field_simp
    ring
  have hB : curved g T h = x 3 := by
    rw [curved,offset_root hh hb hx.main (show g.R = _ from rfl),← mul_div_assoc,
      ← mul_assoc,show 4*T*Rim.gap g*h = x 2 from hA,mul_div_cancel_left₀ _ ha.ne']
  refine ⟨g,recoveredDrift x,⟨hx.lower,hx.upper,?_⟩,?_⟩
  · have hm := hA.trans_lt hx.headroom
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right hm hh.le) (by positivity : 0 ≤ 4*T)
  funext i
  fin_cases i <;> simp [packet,recoveredDrift,hA,hB,mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ hb.ne']

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.data_of_aperture
#print axioms Kasumi.Impact.Atlas.Cylinder.offset_root
#print axioms Kasumi.Impact.Atlas.Cylinder.aperture_of_data
