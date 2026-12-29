import ImpactAtlasSources
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Lift a probe from the three parameters to a space-time test supported in
any given open domain. This will give necessity, including the face laws. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

variable {n : ℕ} {f h : (Fin n → ℝ) → ℝ} {A : Set X}

theorem nice_local (hf : Nice f) : LocallyIntegrable f volume := by
  apply locallyIntegrable_iff.mpr
  intro K hk
  exact (integrable_indicator_iff hk.measurableSet).mp
    ((hf.restrict hk.measurableSet).integrable
      (.intro hk fun _ hx => Set.indicator_of_not_mem hx _))

theorem local_unique {U : Set (Fin n → ℝ)} (hu : IsOpen U) (hf : Nice f) (hh : Nice h)
    (he : ∀ v, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ U →
      (∫ y, f y * v y) = ∫ y, h y * v y) :
    ∀ᵐ x ∂volume, x ∈ U → f x = h x := by
  have hl := ((nice_local hf).sub (nice_local hh)).locallyIntegrableOn U
  have h₀ : ∀ᵐ x ∂volume, x ∈ U → (f - h) x = 0 := by
    apply hu.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
    intro v hv hc hvu
    have h₁ : Integrable (fun x => f x * v x) volume :=
      (hf.mul (nice hv.continuous)).integrable hc.mul_left
    have h₂ : Integrable (fun x => h x * v x) volume :=
      (hh.mul (nice hv.continuous)).integrable hc.mul_left
    simp only [smul_eq_mul,Pi.sub_apply,mul_comm (v _),sub_mul]
    rw [integral_sub h₁ h₂,he v (hv.of_le (by norm_num)) hc hvu,sub_self]
  simp only [Pi.sub_apply,sub_eq_zero] at h₀
  exact h₀

theorem local_plateau {K : Set X} (ha : IsOpen A) (hk : IsCompact K) (hs : K ⊆ A) :
    ∃ φ, Test φ ∧ tsupport φ ⊆ A ∧ ∀ x ∈ K, φ x = 1 := by
  obtain ⟨L,hl,hkl,hla⟩ := exists_compact_between hk ha hs
  obtain ⟨φ,hp,_,he,hf⟩ := exists_msmooth_support_eq_eq_one_iff
    (modelWithCornersSelf ℝ X) isOpen_interior hk.isClosed hkl
  have he' : Function.support φ ⊆ L := he.subset.trans interior_subset
  exact ⟨φ,⟨hp.contDiff.of_le (by norm_num),.of_support_subset_isCompact hl he'⟩,
    (closure_minimal he' hl.isClosed).trans hla,fun x hx => (hf x).mp hx⟩

theorem lift_test (g : Graph) (ha : IsOpen A) {v : Vec → ℝ} (hv : ContDiff ℝ 1 v)
    (hc : HasCompactSupport v) (hu : tsupport v ⊆ face g ⁻¹' A) :
    ∃ φ, Test φ ∧ tsupport φ ⊆ A ∧ ∀ y, φ (face g y) = v y := by
  obtain ⟨χ,hχ,hs,he⟩ := local_plateau ha
    (IsCompact.image (s := tsupport v) hc (face_cont g)) (image_subset_iff.mpr hu)
  refine ⟨fun x => (v (project g.n x)) * χ x,⟨(hv.comp (project_smooth g.n)).mul hχ.smooth,
    hχ.cpt.mul_left⟩,tsupport_mul_subset_right.trans hs,fun y => ?_⟩
  simp only [show project g.n (face g y) = y from project_ins _ _ _]
  by_cases h : v y = 0
  · rw [h,zero_mul]
  rw [he _ (mem_image_of_mem _ (subset_tsupport v h)),mul_one]

theorem area_unique (g : Graph) (ha : IsOpen A) {u v : Vec → ℝ} (hu : Nice u) (hv : Nice v)
    (h : ∀ φ, Test φ → tsupport φ ⊆ A → area g u φ = area g v φ) :
    ∀ᵐ y ∂volume, face g y ∈ A → u y = v y := by
  apply local_unique (ha.preimage (face_cont g)) hu hv
  intro f hf hc hs
  obtain ⟨φ,hp,ht,he⟩ := lift_test g ha hf hc hs
  simpa only [area,he] using h φ hp ht

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.nice_local
#print axioms Kasumi.Impact.Atlas.local_unique
#print axioms Kasumi.Impact.Atlas.local_plateau
#print axioms Kasumi.Impact.Atlas.lift_test
#print axioms Kasumi.Impact.Atlas.area_unique
