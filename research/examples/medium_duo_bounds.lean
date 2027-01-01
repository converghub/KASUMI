import medium_duo_panel
import medium_duo_floors

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

def controlledRates (k : Fin 4 → ℝ) : Set (State Duo) := {d |
    (∀ i, k i ≤ |readout (channel i) d.2.1|) ∧ readout (vec2 1 2) d.2.1 ≤ -(k 1)}

/-- The time boxes supply both the final state and lower bounds on all
five cumulative entries throughout the certified interval. -/
theorem heat_enclosure (I : Inertia duoKernel lake) (x : ℝ → State Duo)
    (hx : ∀ t, 0 ≤ t → Weak (twin I) (vec2 0 1) 0 t x)
    {X V : Set (State Duo)} {T : ℝ} (ht : 0 < T) (hs : start (vec2 0 1) 0 ∈ X)
    (k : Fin 4 → ℝ) (hk : ∀ i, 0 ≤ k i)
    (h : PanelsWith (packedLake I.weight) (controlledRates k) X T V) :
    x T ∈ V ∧ ∀ t ∈ Icc 0 T, (∀ i, (k i)^2*t^3/3 ≤ (x t).2.2.1 i) ∧
      (k 1)^3*t^4/16 ≤ (x t).2.2.2.1 := by
  rw [← packed_eq I] at h
  have hd := fun t ht => (weak_iff.mp (hx t ht)).2 t (right_mem_Icc.mpr ht)
  obtain ⟨_,hv,ha⟩ := swept_bound (x:=x) (fun t ht => (hd t ht).2)
    (fun t ht => (field_lip _ _ (hd t ht).1).at_continuous)
    (by rw [(hx _ le_rfl).1]; exact hs) h
  exact ⟨hv,five_floors I (hx T ht.le) k hk (fun s hs => (ha ht s hs).1)
    (fun s hs => (ha ht s hs).2)⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.heat_enclosure
