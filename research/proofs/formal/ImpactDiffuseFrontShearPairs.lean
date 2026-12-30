import ImpactDiffuseFrontShearJets

/-!
A pair of indistinguishable potentials works for a whole interval of Mach numbers, with all
positive-order thermodynamic derivatives even at the mixed states supplied as extra data.
Their work and heat move in opposite directions, while the same flow trajectory solves the
full system for both.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry Observation

variable {w : Medium} (T : Campaign w) (K : Set ℝ) (G : Plane → ℝ) (u : ℝ)

structure CompatibleShift : Prop where
  certified : Common w G
  transcript : result T G = result T (nominal w)
  preserved : ∀ p ∉ allowed T, G =ᶠ[𝓝 p] nominal w
  columns_eq : ∀ v ∈ columns T, DiffuseFront.profile v G = DiffuseFront.profile v (nominal w)
  offset : ∀ D : Regime, D.toMedium = w → D.mach ∈ K → GermShift D G u

theorem paired_laws (hu : UniformOffset T K) :
    ∃ (F₁ F₂ : Plane → ℝ) (d : ℝ), 0 < d ∧
      CompatibleShift T K F₁ d ∧ CompatibleShift T K F₂ (-d) := by
  obtain ⟨H,r,_,_,hr,hs⟩ := hu
  have ht (v : ℝ) (hv : |v| < r) : CompatibleShift T K (vary (nominal w) H v) v := by
    obtain ⟨hg,hl,hn,hp,he⟩ := hs v hv
    exact ⟨hg,hl,hn,hp,he⟩
  have hm : |r/2| < r := by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr
  exact ⟨_,_,_,half_pos hr,ht _ hm,ht _ (by rwa [abs_neg])⟩

variable {T K G u}

theorem joint_effect (h : CompatibleShift T K G u) (D : Regime)
    (hw : D.toMedium = w) (hm : D.mach ∈ K) :
    DerivativeData D G ∧
    (∀ y, frontWork D G y = D.work + D.m*u ∧ frontHeat D G y = D.heating - D.m*u) ∧
    ∀ P : Waves, Certified D P G ∧
      (∀ a b, a < b → Split D P a b (-(D.m*u*(b-a))) G) ∧
      ∀ x, OnPlane D x → incident D P (x 0) ≠ 0 →
        pvEstimate D P x - frontHeat D G (x 2) = D.m*u := by
  have he := h.offset D hw hm
  have hc := level_shift he
  exact ⟨all_derivatives he,shifted_points D G u hc,fun P => ⟨h.certified D hw P,
    shifted_window D P G u hc,shifted_proxy D P G u hc⟩⟩

theorem shift_separates (h : CompatibleShift T K G u) (D : Regime)
    (hw : D.toMedium = w) (hm : D.mach ∈ K) (hu : u ≠ 0) :
    ∀ y, frontHeat D G y ≠ D.heating ∧ frontWork D G y ≠ D.work := by
  intro y
  obtain ⟨h₁,h₂⟩ := (joint_effect h D hw hm).2.1 y
  rw [h₁,h₂,Ne,Ne,sub_eq_self,add_eq_left]
  exact ⟨mul_ne_zero D.m_pos.ne' hu,mul_ne_zero D.m_pos.ne' hu⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.paired_laws
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.joint_effect
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.shift_separates
