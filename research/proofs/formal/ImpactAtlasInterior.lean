import ImpactAtlasExhaust
import ImpactAtlasVolume

/-! The best upper bound from all smooth tests wholly inside a control volume is the integral of absolute signed defects. It also covers the total mismatch of the measured boundary flux. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Control
open Coupled MeasureTheory Set Filter
open scoped Topology

variable {α : Type} {p : Patch α} {V : α → Scalar} {F : Edge α → ℝ}
    {C : α → Current} {ws : List Wall}

def InteriorProbe (ws : List Wall) (ψ : Scalar) :=
  Test ψ ∧ tsupport ψ ⊆ cell ws ∧ ∀ x, |ψ x| ≤ 1

theorem probe_bound {ψ : Scalar} (h : InteriorProbe ws ψ) : ∀ x, |ψ x| ≤ unit ws x := by
  intro x
  by_cases hx : x ∈ cell ws
  · simpa only [unit,indicator_of_mem hx] using h.2.2 x
  have hz : ψ x = 0 := if_outside ((subset_tsupport ψ).trans h.2.1) hx
  simp [unit,hx,hz]

theorem max_inside (hk : IsCompact (closure (cell ws)))
    (hc : Smooth p C) (hv : Every (fun a => Nice (V a)) p) (hf : RegularFaces F p) :
    IsLUB {r | ∃ ψ, InteriorProbe ws ψ ∧ r = |defect p C V F ψ|}
      (certificate p C V F (unit ws)) := by
  have bv := every_sub hv (density_nice hc)
  have bf := regular_sub hf (jump_nice hc)
  refine ⟨?_,fun r hr => ?_⟩
  · rintro _ ⟨ψ,hp,rfl⟩
    rw [defect_exact hc hv hf hp.1]
    exact variation_bound bv bf (unit_nice _) (unit_compact hk) (probe_bound hp)
  obtain ⟨u,hu,ha⟩ := localized_masks (cell_open ws) bv bf
  have ht := variation_limit bv bf (unit_nice _) (unit_compact hk) unit_support
    (fun n => (hu n).1) ha
  apply le_of_tendsto' ht
  intro n
  have hs := (subset_tsupport (u n)).trans (hu n).2
  have hp : InteriorProbe ws (u n) :=
    ⟨⟨(hu n).1.smooth,.of_support_subset_isCompact hk (hs.trans subset_closure)⟩,
      (hu n).2,(hu n).1.bound⟩
  have he : u n * unit ws = u n := by
    rw [unit,←mask_indicator]
    change (cell ws).indicator (u n * 1) = _
    rw [mul_one]
    exact indicator_eq_self.mpr hs
  rw [he,←defect_exact hc hv hf hp.1]
  exact (le_abs_self _).trans (hr ⟨_,hp,rfl⟩)

theorem controls_net (hk : IsCompact (closure (cell ws))) (hc : Smooth p C)
    (hv : Every (fun a => Nice (V a)) p) (hf : RegularFaces F p) :
    |account V F p (unit ws) - net p C ws (fun _ => 1)| ≤ certificate p C V F (unit ws) := by
  rw [exact_flux hc hk,←account_sub hv (density_nice hc) hf (jump_nice hc)
    (unit_nice ws) (unit_compact hk)]
  exact variation_bound (every_sub hv (density_nice hc)) (regular_sub hf (jump_nice hc))
    (unit_nice _) (unit_compact hk) (fun x => (abs_of_nonneg (unit_nonneg ws x)).le)

end Kasumi.Impact.Atlas.Control
#print axioms Kasumi.Impact.Atlas.Control.probe_bound
#print axioms Kasumi.Impact.Atlas.Control.max_inside
#print axioms Kasumi.Impact.Atlas.Control.controls_net
