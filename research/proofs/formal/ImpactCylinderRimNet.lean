import ImpactCylinderRimInterior

/-! A distributional surface balance fixes the net flux across arbitrary
compactly enclosed graph cells. The layer and cell graphs may intersect. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Control
open scoped Topology

variable {α β I : Type} [Fintype β] {ws : List Wall} {A : Set X}

theorem interior_flux {p : Patch α} {C : α → Current}
    (hc : Smooth p C) (hk : IsCompact (closure (cell ws))) (ha : cell ws ⊆ A)
    (g : β → Graph) (f : β → Vec → ℝ) (hf : ∀ b, Continuous (f b))
    (h : ∀ φ, Test φ → tsupport φ ⊆ A →
      (∫ x, Wedge.work φ (readout p C) x) + ∑ b, area (g b) (f b) φ = 0) :
    net p C ws (fun _ => 1) = ∑ b, area (g b) (f b) (Control.unit ws) := by
  obtain ⟨u,hu,he,hh⟩ := cell_tests hk
  have hm (n : ℕ) := (hu n).1
  have hl (n : ℕ) :
      account (density C) (jump C) p (u n) = ∑ b, area (g b) (f b) (u n) := by
    have hs := h _ (hu n).2.1 ((hu n).2.2.trans ha)
    exact add_left_cancel (((global_weak hc).equation _ (hu n).2.1).trans hs.symm)
  have he' (x : X) (h : Control.unit ws x ≠ 0) := he x (unit_support h)
  have hv := interior_accounts (density_nice hc) (jump_nice hc)
    (unit_nice ws) (unit_compact hk) hm he'
  have hp (b : β) (_ : b ∈ Finset.univ) : Tendsto
      (fun n => area (g b) (f b) (u n * Control.unit ws)) atTop
      (𝓝 (area (g b) (f b) (Control.unit ws))) :=
    interior_limit (nice (hf b)) ((unit_nice ws).comp (face_cont (g b)))
      (face_support _ (unit_compact hk)) hm (face_cont _) (fun _ => he' _)
  rw [exact_flux hc hk]
  simp only [hh,hl] at hv
  apply tendsto_nhds_unique hv
  simpa only [hh] using tendsto_finset_sum _ hp

variable [Fintype I] {p : Flow.Mesh I} {W : β → Surface.Layer (Flow.State I)}

theorem surface_cell (hc : Flow.SmoothFlux p) (hw : Conserves p W A)
    (hk : IsCompact (closure (cell ws))) (ha : cell ws ⊆ A) :
    net p (Flow.summed .mass) ws (fun _ => 1) = 0 ∧
    (∀ i, net p (Flow.summed (.impulse i)) ws (fun _ => 1) =
      ∑ b, area (graph (W b).sheet) (fun y => force (W b).energy y i) (Control.unit ws)) ∧
    net p (Flow.summed .energy) ws (fun _ => 1) =
      ∑ b, area (graph (W b).sheet) (Surface.power (W b).energy) (Control.unit ws) := by
  refine ⟨?_,fun i => ?_,?_⟩
  · have hm := interior_flux (Flow.summed_smooth hc .mass) hk ha
      (fun b : Empty => nomatch b) (fun _ _ => 0) (fun _ => continuous_const)
      (fun φ hp hs => by simpa using (hw φ hp hs).1)
    simpa using hm
  · apply interior_flux (Flow.summed_smooth hc _) hk ha
      (fun b => graph (W b).sheet) (fun b y => force (W b).energy y i)
      (fun b => force_continuous _ _)
    intro φ hp hs
    simpa only [force_work _ _ hp] using (hw φ hp hs).2.1 i
  apply interior_flux (Flow.summed_smooth hc _) hk ha
    (fun b => graph (W b).sheet) (fun b => Surface.power (W b).energy)
    (fun b => power_continuous _)
  intro φ hp hs
  simpa only [power_work _ hp] using (hw φ hp hs).2.2

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.interior_flux
#print axioms Kasumi.Impact.Atlas.Cylinder.surface_cell
