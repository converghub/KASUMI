import ImpactAtlasVariation
import ImpactAtlasEquivalence

/-! Sharp error for an arbitrary proposed bulk and interface source, against
one shared test. No comparison solution enters the bound. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

variable {α : Type} {p : Patch α} {V W : α → Scalar} {F G : Edge α → ℝ}
    {C : α → Current} {φ ψ : Scalar}

theorem account_sub (hv : Every (fun a => Nice (V a)) p)
    (hw : Every (fun a => Nice (W a)) p) (hf : RegularFaces F p) (hg : RegularFaces G p)
    (hp : Nice φ) (hc : HasCompactSupport φ) :
    account (V-W) (F-G) p φ = account V F p φ - account W G p φ := by
  induction p generalizing φ with
  | leaf a =>
    simp only [account,volumeTerm,Pi.sub_apply,sub_mul]
    exact integral_sub (volume_able hv hp hc) (volume_able hw hp hc)
  | split g l r hl hr =>
    rw [Every] at hv hw
    rw [RegularFaces] at hf hg
    simp only [account,splice]
    rw [hl hv.1 hw.1 hf.1 hg.1 (hp.restrict (side_open g _).measurableSet)
        (support_indicator hc _),
      hr hv.2 hw.2 hf.2.1 hg.2.1 (hp.restrict (side_open g _).measurableSet)
        (support_indicator hc _)]
    simp only [area,Function.comp_apply,Pi.sub_apply,sub_mul]
    erw [integral_sub (area_able g hf.2.2 hp hc) (area_able g hg.2.2 hp hc)]
    simp only [Function.comp_apply]
    ring

theorem regular_sub (hf : RegularFaces F p) (hg : RegularFaces G p) :
    RegularFaces (F-G) p := by
  induction p with
  | leaf => trivial
  | split g l r hl hr =>
    rw [RegularFaces] at hf hg ⊢
    exact ⟨hl hf.1 hg.1,hr hf.2.1 hg.2.1,nice_sub hf.2.2 hg.2.2⟩

theorem every_sub (hv : Every (fun a => Nice (V a)) p)
    (hw : Every (fun a => Nice (W a)) p) :
    Every (fun a => Nice ((V-W) a)) p := by
  induction p with
  | leaf a => exact nice_sub (show Nice (V a) from hv) (show Nice (W a) from hw)
  | split g l r hl hr =>
    rw [Every] at hv hw ⊢
    exact ⟨hl hv.1 hw.1,hr hv.2 hw.2⟩

def defect (p : Patch α) (C : α → Current) (V : α → Scalar) (F : Edge α → ℝ) (ψ : Scalar) :=
  (∫ x, Wedge.work ψ (readout p C) x) + account V F p ψ

def certificate (p : Patch α) (C : α → Current) (V : α → Scalar) (F : Edge α → ℝ) :=
  variation (V - density C) (F - jump C) p

theorem defect_exact (hc : Smooth p C) (hv : Every (fun a => Nice (V a)) p)
    (hf : RegularFaces F p) (hp : Test ψ) :
    defect p C V F ψ = account (V - density C) (F - jump C) p ψ := by
  rw [defect,account_sub hv (density_nice hc) hf (jump_nice hc)
    (nice hp.smooth.continuous) hp.cpt]
  linarith only [(global_weak hc).equation ψ hp]

theorem certified (hc : Smooth p C) (hv : Every (fun a => Nice (V a)) p)
    (hf : RegularFaces F p) (hp : Test φ) (hq : Probe φ ψ) :
    |defect p C V F ψ| ≤ certificate p C V F φ := by
  rw [defect_exact hc hv hf hq.1]
  exact variation_bound (every_sub hv (density_nice hc)) (regular_sub hf (jump_nice hc))
    (nice hp.smooth.continuous) hp.cpt hq.2

theorem sharp (hc : Smooth p C) (hv : Every (fun a => Nice (V a)) p)
    (hf : RegularFaces F p) (hp : Test φ) (hn : 0 ≤ φ) :
    IsLUB {r | ∃ ψ, Probe φ ψ ∧ r = |defect p C V F ψ|} (certificate p C V F φ) := by
  refine ⟨?_,fun b hb => ?_⟩
  · rintro _ ⟨ψ,hψ,rfl⟩
    exact certified hc hv hf hp hψ
  apply (variation_lub (every_sub hv (density_nice hc))
    (regular_sub hf (jump_nice hc)) hp hn).2
  rintro _ ⟨ψ,hψ,rfl⟩
  rw [←defect_exact hc hv hf hψ.1]
  exact hb ⟨ψ,hψ,rfl⟩

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.account_sub
#print axioms Kasumi.Impact.Atlas.regular_sub
#print axioms Kasumi.Impact.Atlas.every_sub
#print axioms Kasumi.Impact.Atlas.defect_exact
#print axioms Kasumi.Impact.Atlas.certified
#print axioms Kasumi.Impact.Atlas.sharp
