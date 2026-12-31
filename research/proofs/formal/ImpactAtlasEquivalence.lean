import ImpactAtlasAgree
import ImpactAtlasLocalize

/-! The weak equation is equivalent to *all* visible local divergence and
jump equations. No cancellation on a coincident patch can hide a defect. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

variable {α : Type} {p : Patch α} {A : Set X}
    {V W : α → Scalar} {F G : Edge α → ℝ} {C : α → Current}

theorem source_unique (ha : IsOpen A)
    (hv : Every (fun a => Nice (V a)) p) (hw : Every (fun a => Nice (W a)) p)
    (hf : RegularFaces F p) (hg : RegularFaces G p) :
    SameProbes V W F G p A ↔ EqualData V W F G p A := by
  refine ⟨fun h => ?_,fun e φ _ hs => account_congr e ((subset_tsupport _).trans hs)⟩
  induction p generalizing A with
  | leaf a =>
    refine ⟨local_unique ha (f := V a) (h := W a) hv hw ?_,trivial⟩
    exact fun v hu hc hs => h v ⟨hu,hc⟩ hs
  | split g l r hl hr =>
    rw [Every] at hv hw
    rw [RegularFaces] at hf hg
    have L : EqualData V W F G l (A ∩ side g (-1)) := by
      refine hl (ha.inter (side_open _ _)) hv.1 hw.1 hf.1 hg.1 ?_
      intro φ hp hs
      have ht : Function.support φ ⊆ side g (-1) := fun x hx =>
        (hs (subset_tsupport φ hx)).2
      rw [←test_left V F l r ht,←test_left W G l r ht]
      exact h φ hp (hs.trans inter_subset_left)
    have R : EqualData V W F G r (A ∩ side g 1) := by
      refine hr (ha.inter (side_open _ _)) hv.2 hw.2 hf.2.1 hg.2.1 ?_
      intro φ hp hs
      have ht : Function.support φ ⊆ side g 1 := fun x hx =>
        (hs (subset_tsupport φ hx)).2
      rw [←test_right V F l r ht,←test_right W G l r ht]
      exact h φ hp (hs.trans inter_subset_left)
    refine equal_split.mpr ⟨L,R,area_unique g ha hf.2.2 hg.2.2 ?_⟩
    intro φ hp hs
    have he := h φ hp hs
    have hs' := (subset_tsupport φ).trans hs
    rw [account,account,splice,splice,account_congr L (inside hs'),account_congr R (inside hs'),
      add_right_inj] at he
    exact he

def WeakOn (A : Set X) (C : Current) (S : Source) :=
  ∀ φ, Test φ → tsupport φ ⊆ A → (∫ x, Wedge.work φ C x) + S φ = 0

theorem density_nice (hc : Smooth p C) : Every (fun a => Nice (density C a)) p :=
  every_mono hc fun _ h => nice (divergence_cont h)

theorem weak_iff (ha : IsOpen A) (hc : Smooth p C)
    (hv : Every (fun a => Nice (V a)) p) (hf : RegularFaces F p) :
    WeakOn A (readout p C) (account V F p) ↔
    EqualData (density C) V (jump C) F p A := by
  rw [←source_unique ha (density_nice hc) hv (jump_nice hc) hf]
  have h := (global_weak hc).equation
  constructor
  · intro e φ hp hs
    exact add_left_cancel ((h φ hp).trans (e φ hp hs).symm)
  intro e φ hp hs
  rw [←e φ hp hs]
  exact h φ hp

theorem assemble (hc : Smooth p C) (he : EqualData (density C) V (jump C) F p A)
    {φ : Scalar} (hp : Test φ) (hs : Function.support φ ⊆ A) :
    (∫ x, Wedge.work φ (readout p C) x) + account V F p φ = 0 := by
  rw [←account_congr he hs]
  exact (global_weak hc).equation φ hp

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.source_unique
#print axioms Kasumi.Impact.Atlas.density_nice
#print axioms Kasumi.Impact.Atlas.weak_iff
#print axioms Kasumi.Impact.Atlas.assemble
