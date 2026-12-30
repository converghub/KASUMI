import ImpactArcObserverCombined

/-! The three settings A, B, C carry the strict lower bound together. This follows from the size of its material support and the three separate omission witnesses. No derivative of a new competitor is fixed by hand. -/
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

def triangle (p : Plane) (a : ℝ) := targets p a \ {probeAt p a .D}
def triple (p : Plane) (a : ℝ) := [probeAt p a .A,probeAt p a .B,probeAt p a .C]

theorem three_settings (p : Plane) (ha : 0 < a) :
    sites (triple p a) = triangle p a := by
  have hi := distinct_probe p ha
  rw [triangle,←quartet_sites]
  ext x
  simp only [sites,triple,quartet,mem_setOf_eq,List.mem_cons,List.not_mem_nil,
    or_false,mem_diff,mem_singleton_iff]
  constructor
  · rintro (rfl|rfl|rfl) <;> simp [hi.eq_iff]
  rintro ⟨hm,hn⟩
  rcases hm with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  exact (hn h).elim

theorem count_three (p : Plane) (ha : 0 < a) : (triangle p a).ncard = 3 := by
  have hd : probeAt p a .D ∈ targets p a := ⟨.D,by simp [Four.probes],rfl⟩
  rw [triangle,ncard_diff_singleton_of_mem hd (finite_targets _ _),count_targets p ha]

theorem fewer_rates (m : Models r) (h : B ⊆ A) : rates m A ⊆ rates m B := by
  rintro _ ⟨n,hn,rfl⟩
  exact ⟨n,fun _ hx => hn _ (h hx),rfl⟩

variable (H : Sharp v A V a m)
include H

theorem sharp_lower (hh : B ⊆ targets (hidden r) a)
    (hl : ∀ q ∈ rates m B, Rail.Stability.heat m - width r a < q) :
    triangle (hidden r) a ⊆ B := by
  rintro _ ⟨⟨i,hi,rfl⟩,hd⟩
  by_contra hn
  have hi' : i ≠ .D := by rintro rfl; exact hd rfl
  have ht := hl _ (H.loss B (hh.trans subset_union_right) i hi hn).1
  rw [excursion,if_neg hi',H.same] at ht
  linarith only [ht,H.positiveWidth]

theorem lower_three : ∀ q ∈ rates m (triangle (hidden r) a),
    Rail.Stability.heat m - width r a < q := by
  obtain ⟨l,u,hr,⟨L,hL,hn,hb⟩,_⟩ := sources m (finite_targets (hidden r) a).isCompact
    (H.near.trans inter_subset_right) (unobserved _ H.small)
  have hmid : Rail.Stability.heat m ∈ Ioo l u :=
    hr ▸ (show Rail.Stability.heat m ∈ rates m (targets (hidden r) a) from
      ⟨m,fun _ _ => .rfl,rfl⟩)
  have hsub : Ioo l u ⊆ band v a :=
    (hr.symm.trans ((H.iff_all _ subset_union_right).mpr Subset.rfl)).le
  have hlow := ((Ioo_subset_Ioo_iff (hmid.1.trans hmid.2)).mp hsub).1
  have he : ∀ q ∈ rates m L, Rail.Stability.heat m - width r a < q := by
    rw [H.same]
    exact fun q hq => hlow.trans_lt (hb q hq)
  have heq := Set.eq_of_subset_of_ncard_le (sharp_lower H hL he)
    (hn.trans (count_three _ H.small).ge) ((finite_targets _ _).subset hL)
  rwa [heq]

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.three_settings
#print axioms Kasumi.Impact.Atlas.ArcObserver.count_three
#print axioms Kasumi.Impact.Atlas.ArcObserver.fewer_rates
#print axioms Kasumi.Impact.Atlas.ArcObserver.sharp_lower
#print axioms Kasumi.Impact.Atlas.ArcObserver.lower_three
