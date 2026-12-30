import ImpactDiffuseFrontSweep
import ImpactDiffuseFrontAmbiguity

/-! Changing one unscanned band while preserving complete calibrated profiles at all scanned shock
strengths. The same law still supports every shock in this material. -/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry Observation

variable (D : Regime) (Q : Sweep) (a b : ℝ)

def replayPoints : List Plane → Protocol (experiment D)
  | [] => .stop
  | p::L => .inspect p (fun _ => replayPoints L)

theorem replay_data (L : List Plane) :
    windows (replayPoints D L) = [] ∧ probes (replayPoints D L) = L := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons p L ih => simp [replayPoints,windows,probes,ih.1,ih.2]

theorem patch_points {V : Set Plane} (hv : IsOpen V) (hv' : arc D a b ⊆ V)
    (ha : a < b) (L : List Plane) : Family (replayPoints D L) V a b := by
  apply invisible _ hv _ _ ha
  intro hm
  have hw := (replay_data D L).1
  have h0 : IsEmpty (Index (replayPoints D L)) := ⟨fun i => by simpa [hw] using i.isLt⟩
  obtain ⟨c,hc⟩ := on_patch _ _ hv hm
  have he := hc _ (compact_arc D a b).measurableSet hv'
  rw [diagonal D a b ha,Finset.sum_of_isEmpty] at he
  exact (mul_pos D.m_pos (sub_pos.mpr ha)).ne' he

theorem vary_unscanned (ha : a < b) (hn : D.r⁻¹ ∉ slices Q (energy D))
    {U : Set ℝ} (hu : IsOpen U) (ht : D.r⁻¹ ∈ U) :
    ∃ (H : Plane → ℝ) (d : ℝ), Observation.Probe (omitted D Q ∩ {p | p 0 ∈ U}) H ∧ 0 < d ∧
      ∀ x : ℝ, |x| < d →
        let G := vary (energy D) H x
        common D Q G ∧ (∀ τ ∉ U, profile τ G = profile τ (energy D)) ∧ Split D a b x G := by
  have hc : Continuous (fun p : Plane => p 0) := (EuclideanSpace.proj (𝕜:=ℝ) 0).continuous
  let V := omitted D Q ∩ {p : Plane | p 0 ∈ U}
  have hv : IsOpen V := (open_omitted D Q).inter (hu.preimage hc)
  have hs : arc D a b ⊆ V := image_subset_iff.mpr fun _ _ => ⟨hn,ht⟩
  let L := points Q (energy D)
  obtain ⟨H,d,hH,hd,hr⟩ := patch_points D a b hv hs ha L
  refine ⟨H,d,hH,hd,fun x hx => ?_⟩
  obtain ⟨hG,hv',hl,hsp⟩ := hr x hx
  have he := ((replies_match (replayPoints D L) _).mp hl).2
  rw [(replay_data D L).2] at he
  refine ⟨⟨universal D hG.1.1,preserved D Q inter_subset_left hv' he⟩,?_,hsp⟩
  intro τ hτ
  apply (profile_iff _).mpr
  intro p hp
  exact hv' p (fun h => hτ (hp ▸ h.2))

theorem band_iff (ha : a < b) :
    (∀ G, common D Q G → Calorimetry.shock (experiment D) G (sensor D a b).φ =
      D.heating * (b-a)) ↔ D.r⁻¹ ∈ slices Q (energy D) := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨H,d,_,hd,hr⟩ := vary_unscanned D Q a b ha hn isOpen_univ (mem_univ _)
    obtain ⟨hc,_,_,_,he⟩ := hr (d/2) (by rw [abs_of_pos (half_pos hd)]; exact half_lt_self hd)
    exact (half_pos hd).ne' (add_eq_left.mp (he.symm.trans (h _ hc)))
  intro ht G hg
  have h := ((same_replies Q _ _).mp hg.2).1 D.r⁻¹ ht
  rw [(profile_windows D (hg.1 D rfl).accounts.1.1 h _).1,base_shock,
    max_eq_left (sub_pos.mpr ha).le]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.replay_data
#print axioms Kasumi.Impact.Atlas.DiffuseFront.patch_points
#print axioms Kasumi.Impact.Atlas.DiffuseFront.vary_unscanned
#print axioms Kasumi.Impact.Atlas.DiffuseFront.band_iff
