import ImpactAtlasConservation

/-! A zero certificate for every compact observation window is equivalent
to the corresponding weak equation in the open domain. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

variable {φ ψ : Scalar} {A : Set X}

theorem envelope (ha : IsOpen A) (ht : Test ψ) (hs : tsupport ψ ⊆ A) :
    ∃ φ, Test φ ∧ 0 ≤ φ ∧ tsupport φ ⊆ A ∧ Probe φ ψ := by
  obtain ⟨χ,hc,hk,hf⟩ := local_plateau ha (show IsCompact (tsupport ψ) from ht.cpt) hs
  let v := ψ * ψ + χ * χ
  have hn (x : X) : |ψ x| ≤ v x := by
    change |ψ x| ≤ ψ x * ψ x + χ x * χ x
    by_cases he : ψ x = 0
    · simpa only [he,zero_mul,abs_zero,zero_add] using mul_self_nonneg (χ x)
    rw [hf x (subset_tsupport ψ he)]
    nlinarith only [sq_nonneg (|ψ x| - 1),sq_abs (ψ x),sq_nonneg (ψ x)]
  refine ⟨v,⟨(ht.smooth.mul ht.smooth).add (hc.smooth.mul hc.smooth),
    ht.cpt.mul_left.add hc.cpt.mul_left⟩,fun x => (abs_nonneg _).trans (hn x),?_,ht,hn⟩
  apply subset_trans (b := tsupport ψ ∪ tsupport χ) _ (union_subset hs hk)
  apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro x hx
  by_cases h : ψ x = 0
  · exact Or.inr (subset_tsupport χ (show χ x ≠ 0 from fun e => hx (by simp [v,h,e])))
  exact Or.inl (subset_tsupport ψ h)

theorem smaller_support (hq : Probe φ ψ) : tsupport ψ ⊆ tsupport φ := by
  apply closure_mono
  intro x hx he
  have h := hq.2 x
  rw [show φ x = 0 from he] at h
  exact hx (abs_nonpos_iff.mp h)

variable {α : Type} {p : Patch α} {C : α → Current} {V : α → Scalar} {F : Edge α → ℝ}

theorem zero_iff (ha : IsOpen A) (hc : Smooth p C) (hv : Every (fun a => Nice (V a)) p)
    (hf : RegularFaces F p) :
    (∀ φ, Test φ → 0 ≤ φ → tsupport φ ⊆ A → certificate p C V F φ = 0) ↔
      WeakOn A (readout p C) (account V F p) := by
  constructor
  · intro e v ht hs
    obtain ⟨w,hw,hp,hk,hq⟩ := envelope ha ht hs
    apply abs_nonpos_iff.mp
    exact (certified hc hv hf hw hq).trans_eq (e w hw hp hk)
  intro e v ht hn hs
  have h := sharp hc hv hf ht hn
  have H (u : Scalar) (hu : Probe v u) : defect p C V F u = 0 :=
    e u hu.1 ((smaller_support hu).trans hs)
  apply le_antisymm
  · apply h.2
    rintro _ ⟨u,hu,rfl⟩
    rw [H u hu,abs_zero]
  have hq : Probe v v := ⟨ht,fun x => (abs_of_nonneg (hn x)).le⟩
  exact (abs_nonneg _).trans (h.1 ⟨v,hq,rfl⟩)

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.envelope
#print axioms Kasumi.Impact.Atlas.smaller_support
#print axioms Kasumi.Impact.Atlas.zero_iff
