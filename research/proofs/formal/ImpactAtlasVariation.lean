import ImpactAtlasSaturation

/-! Exact weighted variation. The lower bound uses one common C¹ test, not
independent weights assigned after separating the surfaces. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

variable {α : Type} {p : Patch α} {V : α → Scalar} {F : Edge α → ℝ}
    {A : Set X} {u : ℕ → Scalar} {φ ψ : Scalar}

def variation (V : α → Scalar) (F : Edge α → ℝ) :=
  account (fun a x => |V a x|) (fun e => |F e|)

theorem indicator_bound (B : Set X) (h : ∀ x, |ψ x| ≤ φ x) :
    ∀ x, |B.indicator ψ x| ≤ B.indicator φ x := by
  intro x
  by_cases hx : x ∈ B <;> simp [hx,h]

theorem variation_bound (hv : Every (fun a => Nice (V a)) p) (hf : RegularFaces F p)
    (hp : Nice φ) (hc : HasCompactSupport φ) (hb : ∀ x, |ψ x| ≤ φ x) :
    |account V F p ψ| ≤ variation V F p φ := by
  induction p generalizing φ ψ with
  | leaf a => exact pair_bound (show Nice (V a) from hv) hp hc hb
  | split g l r hl hr =>
    rw [Every] at hv
    rw [RegularFaces] at hf
    have h₁ := hl hv.1 hf.1 (hp.restrict (side_open g (-1)).measurableSet)
      (support_indicator hc _) (indicator_bound _ hb)
    have h₂ := hr hv.2 hf.2.1 (hp.restrict (side_open g 1).measurableSet)
      (support_indicator hc _) (indicator_bound _ hb)
    have h₃ := pair_bound hf.2.2 (hp.comp (face_cont g)) (face_support g hc)
      (v := ψ ∘ face g) (fun y => hb _)
    rw [account,splice]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

theorem mask_indicator (B : Set X) (a φ : Scalar) :
    B.indicator (a * φ) = a * B.indicator φ := by
  ext x
  by_cases hx : x ∈ B <;> simp [hx]

theorem variation_limit (hv : Every (fun a => Nice (V a)) p) (hf : RegularFaces F p)
    (hp : Nice φ) (hc : HasCompactSupport φ) (hs : Function.support φ ⊆ A)
    (hu : ∀ n, Mask (u n)) (ha : Aligned p A V F u) :
    Tendsto (fun n => account V F p (u n * φ)) atTop (𝓝 (variation V F p φ)) := by
  induction p generalizing A φ with
  | leaf a =>
    exact limit_volume (show Nice (V a) from hv) hp hc hu
      (ha.1.mono fun _ hx h => hx (hs h))
  | split g l r hl hr =>
    rw [Every] at hv
    rw [RegularFaces] at hf
    obtain ⟨bl,br⟩ := bulk_iff.mp ha.1
    have he := ha.2
    rw [OnEdges] at he
    obtain ⟨sl,sr,se⟩ := he
    have h₁ := hl hv.1 hf.1 (hp.restrict (side_open g (-1)).measurableSet)
      (support_indicator hc _) (inside hs) ⟨bl,sl⟩
    have h₂ := hr hv.2 hf.2.1 (hp.restrict (side_open g 1).measurableSet)
      (support_indicator hc _) (inside hs) ⟨br,sr⟩
    have h₃ := limit_area g hf.2.2 hp hc hu (se.mono fun _ hx h => hx (hs h))
    simp only [account,splice,mask_indicator]
    exact (h₁.add h₂).add h₃

def Probe (φ ψ : Scalar) := Test ψ ∧ ∀ x, |ψ x| ≤ φ x

theorem mask_probe (h : Test φ) (hp : 0 ≤ φ) {v : Scalar} (hv : Mask v) :
    Probe φ (v * φ) := by
  refine ⟨⟨hv.smooth.mul h.smooth,h.cpt.mul_left⟩,fun x => ?_⟩
  rw [Pi.mul_apply,abs_mul,abs_of_nonneg (show 0 ≤ φ x from hp x)]
  exact mul_le_of_le_one_left (hp x) (hv.bound x)

theorem variation_lub (hv : Every (fun a => Nice (V a)) p) (hf : RegularFaces F p)
    (hp : Test φ) (hn : 0 ≤ φ) :
    IsLUB {r | ∃ ψ, Probe φ ψ ∧ r = |account V F p ψ|} (variation V F p φ) := by
  refine ⟨?_,fun c hb => ?_⟩
  · rintro _ ⟨ψ,hψ,rfl⟩
    exact variation_bound hv hf (nice hp.smooth.continuous) hp.cpt hψ.2
  obtain ⟨u,hu,ha⟩ := polar_sequence (A := univ) hv hf
  have ht := variation_limit hv hf (nice hp.smooth.continuous) hp.cpt (subset_univ _) hu ha
  exact le_of_tendsto' ht fun n =>
    (le_abs_self _).trans (hb ⟨_,mask_probe hp hn (hu n),rfl⟩)

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.indicator_bound
#print axioms Kasumi.Impact.Atlas.variation_bound
#print axioms Kasumi.Impact.Atlas.mask_indicator
#print axioms Kasumi.Impact.Atlas.variation_limit
#print axioms Kasumi.Impact.Atlas.mask_probe
#print axioms Kasumi.Impact.Atlas.variation_lub
