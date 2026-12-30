import ImpactAtlasNet
import ImpactAtlasLocalize

/-! The net flux depends only on values on the closure. The unweighted divergence formula needs no support assumption on the original current. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Control
open Coupled MeasureTheory Set Filter
open scoped Topology

variable {α : Type} {C : α → Current} {p : Patch α} {φ ψ : Scalar}

theorem face_closed (w : Wall) (ws : List Wall) :
    ∀ᵐ y ∂volume, y ∈ visible w ws → face w.g y ∈ closure (cell (w::ws)) := by
  filter_upwards [enters_all w ws] with y hy hv
  apply mem_closure_of_tendsto (step w.g w.s y)
  filter_upwards [hy,self_mem_nhdsWithin] with t ht hp
  refine ⟨?_,ht.mpr hv⟩
  have hs : 0 < t := hp
  change 0 < w.s * level w.g (offset w.g y (w.s*t))
  rw [level_offset]
  rcases w.sign with h|h <;> simpa [h] using hs

theorem outgoing_congr {w : Wall} {ws : List Wall}
    (h : EqOn φ ψ (closure (cell (w::ws)))) :
    outgoing w ws p C φ = outgoing w ws p C ψ := by
  unfold outgoing area
  congr 1
  apply integral_congr_ae
  filter_upwards [face_closed w ws] with y hy
  by_cases hv : y ∈ visible w ws
  · rw [h (hy hv)]
  simp [inside,hv]

theorem net_congr (ws : List Wall) (h : EqOn φ ψ (closure (cell ws))) :
    net p C ws φ = net p C ws ψ := by
  induction ws generalizing φ ψ with
  | nil => rfl
  | cons w ws ih =>
    simp only [net,outgoing_congr h]
    congr 1
    apply ih
    intro x hx
    by_cases hs : x ∈ site w
    · rw [indicator_of_mem hs,indicator_of_mem hs]
      exact h ((side_open w.g w.s).inter_closure ⟨hs,hx⟩)
    simp [hs]

def unit (ws : List Wall) : Scalar := (cell ws).indicator (fun _ => 1)

theorem exact_flux (h : Smooth p C) {ws : List Wall} (hk : IsCompact (closure (cell ws))) :
    net p C ws (fun _ => 1) = account (density C) (jump C) p (unit ws) := by
  obtain ⟨φ,hp,_,he⟩ := local_plateau isOpen_univ hk (subset_univ _)
  rw [←net_congr (φ := φ) ws (fun _ hx => he _ hx),gauss h ws hp]
  have a : (cell ws).indicator φ = unit ws := by
    funext x
    by_cases hx : x ∈ cell ws
    · simp [unit,hx,he x (subset_closure hx)]
    simp [unit,hx]
  have b : (cell ws).indicator (Wedge.work φ (readout p C)) = fun _ => 0 := by
    funext x
    by_cases hx : x ∈ cell ws
    · have e : φ =ᶠ[𝓝 x] fun _ => 1 :=
        ((cell_open ws).eventually_mem hx).mono (fun y hy => he y (subset_closure hy))
      simp [hx,Wedge.work,dx,e.fderiv_eq]
    simp [hx]
  rw [a,b,integral_zero,add_zero]

end Kasumi.Impact.Atlas.Control
#print axioms Kasumi.Impact.Atlas.Control.face_closed
#print axioms Kasumi.Impact.Atlas.Control.outgoing_congr
#print axioms Kasumi.Impact.Atlas.Control.net_congr
#print axioms Kasumi.Impact.Atlas.Control.exact_flux
