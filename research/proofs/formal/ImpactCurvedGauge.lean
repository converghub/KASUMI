import ImpactCurvedFraction
import ImpactCurvedVorticity

/-! The entire net thermal distribution can be held fixed by changing
the incident Mach number and rescaling both profiles by the same factor.
This preserves true jumps and nonzero incident bulk vorticity. Every test
sees the same new irreversible fraction simultaneously. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

variable (H : Sheet) (f g : Profile) (p q : Params) (D : ℝ)

def rescale : Profile where
  u y := coeff p / coeff q * f.u y
  smooth := contDiff_const.mul f.smooth
  pos y := mul_pos (div_pos (coeff_pos p) (coeff_pos q)) (f.pos y)

theorem scaled_image : thermalImage H (rescale f p q) (rescale g p q) q =
    thermalImage H f g p := by
  funext y
  simp only [thermalImage,sound,rescale]
  split <;> rw [←mul_assoc,mul_div_cancel₀ _ (coeff_pos q).ne']

theorem scaled_data :
    SameData (mesh H f g p D) (mesh H (rescale f p q) (rescale g p q) q D) :=
  data_iff.mpr ⟨rfl,Eventually.of_forall (congrFun (scaled_image H f g p q).symm)⟩

theorem scaled_jump (z : ℝ) :
    sheetJump H (rescale f p q) (rescale g p q) q D (up q) z ≠ 0 ↔
      sheetJump H f g p D (up p) z ≠ 0 := by
  rw [incident_jump,incident_jump]
  exact not_congr (mul_right_inj' (div_pos (coeff_pos p) (coeff_pos q)).ne')

theorem scaled_curl (x : X) :
    Crossing.curlZ (Crossing.branch (rescale f p q) q (up q) D) x ≠ 0 ↔
      Crossing.curlZ (Crossing.branch f p (up p) D) x ≠ 0 := by
  have e : deriv (rescale f p q).u (x 2) = coeff p / coeff q * deriv f.u (x 2) :=
    (((f.smooth.differentiable (by norm_num) _).hasDerivAt).const_mul _).deriv
  rw [Crossing.curl_formula,Crossing.curl_formula,e]
  simp [up,(zero_lt_one.trans p.incident).ne',(zero_lt_one.trans q.incident).ne',
    (coeff_pos p).ne',(coeff_pos q).ne']

theorem all_shares {θ : ℝ} (ht : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ r : Params, r.γ = 2 ∧
      SameData (mesh H f g p D) (mesh H (rescale f p r) (rescale g p r) r D) ∧
      ∀ φ, Test φ → reading H (rescale f p r) (rescale g p r) r D φ =
        θ * Flow.observed (mesh H f g p D) φ := by
  obtain ⟨r,hr,he⟩ := fraction_onto ht
  refine ⟨r,hr,scaled_data H f g p r D,fun φ hp => ?_⟩
  rw [share _ _ _ _ _ hp,he,scaled_data H f g p r D φ hp]

def possible (φ : Scalar) : Set ℝ :=
  {a | ∃ (u v : Profile) (r : Params), r.γ = 2 ∧ SameData (mesh H f g p D) (mesh H u v r D) ∧
    reading H u v r D φ = a}

theorem possible_eq {φ : Scalar} (hp : Test φ) (ho : 0 < Flow.observed (mesh H f g p D) φ) :
    possible H f g p D φ = Ioo 0 (Flow.observed (mesh H f g p D) φ) := by
  ext a
  constructor
  · rintro ⟨u,v,r,_,he,rfl⟩
    rw [share _ _ _ _ _ hp,←he _ hp]
    exact ⟨mul_pos (fraction_between r).1 ho,mul_lt_of_lt_one_left ho (fraction_between r).2⟩
  intro ha
  have ht : a / Flow.observed (mesh H f g p D) φ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos ha.1 ho,(div_lt_one ho).mpr ha.2⟩
  obtain ⟨r,hr,he,h⟩ := all_shares H f g p D ht
  exact ⟨_,_,r,hr,he,(h _ hp).trans (div_mul_cancel₀ _ ho.ne')⟩

theorem calibrate {K : Sheet} {u v : Profile} {E : ℝ}
    (h : SameData (mesh H f g p D) (mesh K u v q E))
    (hp : p.γ = 2) (hq : q.γ = 2) {φ : Scalar} (hφ : Test φ)
    (hn : Flow.observed (mesh H f g p D) φ ≠ 0)
    (he : reading H f g p D φ = reading K u v q E φ) :
    p.M = q.M ∧ ∀ ψ, Test ψ → reading H f g p D ψ = reading K u v q E ψ := by
  rw [share _ _ _ _ _ hφ,share _ _ _ _ _ hφ,←h φ hφ] at he
  have ht := mul_right_cancel₀ hn he
  refine ⟨fraction_injective p hp hq ht,fun ψ hψ => ?_⟩
  rw [share _ _ _ _ _ hψ,share _ _ _ _ _ hψ,ht,h ψ hψ]

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.scaled_image
#print axioms Kasumi.Impact.Atlas.Curved.scaled_data
#print axioms Kasumi.Impact.Atlas.Curved.scaled_jump
#print axioms Kasumi.Impact.Atlas.Curved.scaled_curl
#print axioms Kasumi.Impact.Atlas.Curved.all_shares
#print axioms Kasumi.Impact.Atlas.Curved.possible_eq
#print axioms Kasumi.Impact.Atlas.Curved.calibrate
