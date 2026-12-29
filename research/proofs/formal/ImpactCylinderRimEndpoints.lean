import ImpactCylinderRimOrder

/-! Observable radius and tension intervals. When both endpoint checks
pass, each endpoint pair is attained by a physical cylinder producing
the given four readings within the specified absolute error. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def endpoint (s : Quartet) (δ : ℝ) : Quartet :=
  ![demix s 0,demix s 1,demix s 2,demix s 3+δ]

def consistent (r : Rig) (f : Profile) (d : Arc) (T h L ε : ℝ)
    (s : Quartet) (g : Arc) :=
  Aperture g d h L ∧ ∃ u, fitsReadings r f g d u T h ε s

variable {r c} {d : Arc} {T h L ε δ : ℝ} {s : Quartet}

theorem endpoint_attained (hh : 0 < h) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k)
    (hδ : |δ| ≤ ε) (he : AdmissibleData d T h L (endpoint s δ)) :
    ∃ g, consistent r f d T h L ε s g ∧
      g.R = recoveredRadius h (endpoint s δ) ∧ g.σ = recoveredTension T (endpoint s δ) := by
  obtain ⟨g,u,hg,hu⟩ := aperture_of_data hh hT he
  have hs : h ≤ g.R/2 := by linarith [hg.lower]
  have hc := extracted_parameters u hh hs hT
  rw [hu] at hc
  refine ⟨g,⟨hg,(projected f hh hs hg.upper.le hT ht).mpr ?_⟩,
    congrFun hc.symm 0,congrFun hc.symm 1⟩
  have h₁ : direct g T h = demix s 2 := congrFun hu 2
  have h₂ : curved g T h = demix s 3+δ := congrFun hu 3
  simpa [h₁,h₂] using hδ

theorem sharp_geometry (hh : 0 < h) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) (hε : 0 ≤ ε)
    (hl : AdmissibleData d T h L (endpoint s ε))
    (hu : AdmissibleData d T h L (endpoint s (-ε))) :
    (∀ g, consistent r f d T h L ε s g →
      g.R ∈ Icc (recoveredRadius h (endpoint s ε)) (recoveredRadius h (endpoint s (-ε))) ∧
      g.σ ∈ Icc (recoveredTension T (endpoint s ε)) (recoveredTension T (endpoint s (-ε)))) ∧
    (∃ g, consistent r f d T h L ε s g ∧
      g.R = recoveredRadius h (endpoint s ε) ∧ g.σ = recoveredTension T (endpoint s ε)) ∧
    (∃ g, consistent r f d T h L ε s g ∧
      g.R = recoveredRadius h (endpoint s (-ε)) ∧ g.σ = recoveredTension T (endpoint s (-ε))) := by
  refine ⟨?_,endpoint_attained f hh hT ht (abs_of_nonneg hε).le hl,
    endpoint_attained f hh hT ht (by rw [abs_neg,abs_of_nonneg hε]) hu⟩
  rintro g ⟨hg,hq⟩
  have hs : h ≤ g.R/2 := by linarith [hg.lower]
  have hf := (projected f hh hs hg.upper.le hT ht).mp hq
  have hb := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans hf)
  obtain ⟨hm,hp⟩ := (scalar_diamond _ _ _).mpr hf
  let x := packet g 0 T h
  have hx : AdmissibleData d T h L x := data_of_aperture _ hh hT hg
  have h₁ := joint_order hh hT hl hx
    (show curved g T h ≤ demix s 3 + ε by linarith)
    (show demix s 2 - direct g T h ≤ demix s 3 + ε - curved g T h by linarith [abs_le.mp hp])
  have h₂ := joint_order hh hT hx hu
    (show demix s 3 + -ε ≤ curved g T h by linarith)
    (show direct g T h - demix s 2 ≤ curved g T h - (demix s 3 + -ε) by linarith [abs_le.mp hp])
  have he := extracted_parameters 0 hh hs hT
  have hr : recoveredRadius h x = g.R := congrFun he 0
  have hσ : recoveredTension T x = g.σ := congrFun he 1
  rw [hr,hσ] at h₁ h₂
  exact ⟨⟨h₁.1,h₂.1⟩,⟨h₁.2,h₂.2⟩⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.endpoint_attained
#print axioms Kasumi.Impact.Atlas.Cylinder.sharp_geometry
