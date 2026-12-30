import ImpactCurvedSheet

/-! For the actual velocity (U,0,0), curl is (0,∂₃U,-∂₂U).
Its singular density per sheet coordinate volume is
(0,-H' [U],-[U]). No front or intersection measure is omitted. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

variable (H : Sheet) (f g : Profile) (p : Params) (D : ℝ)

def bulkCurl : Scalar := bulk (mesh H f g p D) (fun m => Crossing.curlZ (m.phase ()))

theorem curl_density :
    bulk (mesh H f g p D) (density (componentFlux 2)) = -bulkCurl H f g p D ∧
    bulk (mesh H f g p D) (density (componentFlux 3)) = 0 := by
  have h : Every (fun m => ∀ x, density (componentFlux 2) m x =
      -Crossing.curlZ (m.phase ()) x ∧ density (componentFlux 3) m x = 0)
      (mesh H f g p D) := by
    refine regions H f g p D fun u s x => ?_
    rw [component_density,component_density]
    change grad (Crossing.branch u p s D) x 0 1 =
      -Crossing.curlZ (Crossing.branch u p s D) x ∧ grad (Crossing.branch u p s D) x 0 2 = 0
    simp +decide [Crossing.curlZ,Crossing.gradient,shearGrad]
  exact ⟨funext fun x => (every_select h x x).1,funext fun x => (every_select h x x).2⟩

theorem sheet_density (a : Vec) :
    slipTrace H f g p D a * dx 2 (level (wall H)) (face (wall H) a) = slipTrace H f g p D a ∧
    slipTrace H f g p D a * dx 3 (level (wall H)) (face (wall H) a) =
      -(deriv H.h (a 2) * slipTrace H f g p D a) := by
  simp +decide [wall_dx,basis,Pi.single_apply,wall_face,mul_comm]

theorem curl_weak {φ : Scalar} (hp : Test φ) :
    -(∫ x, velocity H f g p D x * dx 3 φ x) =
      area (wall H) (fun a => -(deriv H.h (a 2) * slipTrace H f g p D a)) φ ∧
    (∫ x, velocity H f g p D x * dx 2 φ x) =
      volumeTerm (bulkCurl H f g p D) φ - area (wall H) (slipTrace H f g p D) φ := by
  obtain ⟨hb,hz⟩ := curl_density H f g p D
  constructor
  · have h := transverse_weak H f g p D 3 (.inr rfl) hp
    rw [hz,show volumeTerm 0 φ = 0 by simp [volumeTerm],zero_add] at h
    simp only [(fun a => (sheet_density H f g p D a).2)] at h
    exact neg_eq_of_add_eq_zero_right h
  have h := transverse_weak H f g p D 2 (.inl rfl) hp
  have he : volumeTerm (-bulkCurl H f g p D) φ = -volumeTerm (bulkCurl H f g p D) φ := by
    simp [volumeTerm,integral_neg]
  rw [hb,he] at h
  simp only [(fun a => (sheet_density H f g p D a).1)] at h
  linarith only [h]

theorem recover_velocity {K : Sheet} {u v : Profile} {E : ℝ}
    (h : SameData (mesh H f g p D) (mesh K u v p E)) :
    velocity H f g p D = velocity K u v p E := by
  have formula (R : Sheet) (a b : Profile) (c : ℝ) (x : X) :
      velocity R a b p c x =
      (atSide p c x).a * (minus R a b p (x 2) (x 3) / coeff p) + c := by
    simp only [velocity,bulk,mesh,wave,select,axial,atSide,minus,wall_level,sub_nonpos,
      mul_div_cancel_left₀ _ (coeff_pos p).ne']
    split <;> split <;> simp [region,Crossing.branch,Crossing.speed,Crossing.ν]
  funext x
  rw [formula,formula,(traces_equal h _ _).1,speed_unique h]

theorem recover_weak_curl {K : Sheet} {u v : Profile} {E : ℝ}
    (h : SameData (mesh H f g p D) (mesh K u v p E)) {φ : Scalar} (hp : Test φ) :
    area (wall H) (fun a => -(deriv H.h (a 2) * slipTrace H f g p D a)) φ =
      area (wall K) (fun a => -(deriv K.h (a 2) * slipTrace K u v p E a)) φ ∧
    volumeTerm (bulkCurl H f g p D) φ - area (wall H) (slipTrace H f g p D) φ =
      volumeTerm (bulkCurl K u v p E) φ - area (wall K) (slipTrace K u v p E) φ := by
  obtain ⟨h₁,h₂⟩ := curl_weak H f g p D hp
  rw [recover_velocity H f g p D h] at h₁ h₂
  exact ⟨h₁.symm.trans (curl_weak K u v p E hp).1,h₂.symm.trans (curl_weak K u v p E hp).2⟩

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.curl_density
#print axioms Kasumi.Impact.Atlas.Curved.sheet_density
#print axioms Kasumi.Impact.Atlas.Curved.curl_weak
#print axioms Kasumi.Impact.Atlas.Curved.recover_velocity
#print axioms Kasumi.Impact.Atlas.Curved.recover_weak_curl
