import ImpactArcObserverWidth

/-! Local sharpness at any fixed experiment with any compact prior catalogue away from the hidden state. The baseline may change away from the prescribed germs. The heat rate at the baseline and hence every gauge reading is preserved. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

variable {A B V : Set Plane} {a : ℝ} {v m : Models r}

structure Sharp (v : Models r) (A V : Set Plane) (a : ℝ) (m : Models r) : Prop where
  small : 0 < a
  positiveWidth : 0 < width r a
  keep : Envelope.Fits v.F m.F (insert (hidden r) (stations r ∪ A))
  same : Rail.Stability.heat m = Rail.Stability.heat v
  size : (targets (hidden r) a).ncard = 4
  near : targets (hidden r) a ⊆ V ∩ positive
  off : Disjoint (insert (hidden r) (stations r ∪ A)) (targets (hidden r) a)
  iff_all : ∀ B ⊆ stations r ∪ A ∪ targets (hidden r) a,
    rates m B = band v a ↔ targets (hidden r) a ⊆ B
  loss : ∀ B ⊆ stations r ∪ A ∪ targets (hidden r) a, ∀ i ∈ Four.probes,
    probeAt (hidden r) a i ∉ B → excursion v a i ∈ rates m B \ band v a

theorem sharp_scale (H : Ready v.F (hidden r) (stations r ∪ A) V a) :
    ∃ m : Models r, Sharp v A V a m := by
  obtain ⟨G,hg⟩ := install H
  have he (i : Bool) := hg.keep _ (mem_insert_of_mem _ (.inl (visible r i)))
  let m : Models r := ⟨G,fun y _ => hg.good y,(he false).trans v.match_pair.1,
    (he true).trans v.match_pair.2⟩
  have hi : Installed v.F (hidden r) (stations r ∪ A) a m.F := hg
  refine ⟨m,H.scale,width_pos r H.scale,hg.keep,?_,count_targets _ H.scale,location H,
    off_catalogue H,fun _ hb => band_iff H hi hb,fun _ hb _ hh => band_missed H hi hb hh⟩
  exact (same_hidden m v).mpr (hg.keep _ (mem_insert _ _)).eq_of_nhds

theorem local_sharpness (v : Models r) (hc : IsCompact A) (hs : A ⊆ positive)
    (hn : hidden r ∉ A) (hV : V ∈ 𝓝 (hidden r)) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ m : Models r, Sharp v A V a m := by
  exact (small_scale v.stable (missing r).1 (fun h => h.elim (elsewhere r) hn)
    ((finite r).isCompact.union hc) (union_subset (positive_stations r) hs) hV).mono
    fun _ hh => sharp_scale hh

theorem four_necessary (hs : Sharp v A V a m) (hb : B ⊆ stations r ∪ A ∪ targets (hidden r) a)
    (hf : B.Finite) (he : rates m B = rates m (A ∪ targets (hidden r) a)) : 4 ≤ B.ncard := by
  have h := (hs.iff_all _ (union_subset_union_left _ subset_union_right)).mpr
    (subset_union_right (s := A))
  rw [←hs.size]
  exact Set.ncard_le_ncard ((hs.iff_all B hb).mp (he.trans h)) hf

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.sharp_scale
#print axioms Kasumi.Impact.Atlas.ArcObserver.local_sharpness
#print axioms Kasumi.Impact.Atlas.ArcObserver.four_necessary
