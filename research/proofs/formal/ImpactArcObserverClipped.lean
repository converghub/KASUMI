import ImpactArcObserverShift

/-! Sharp mixed observations. Three actual material inspections and one noisy calorimeter yield a half-open interval. No strict subset of these records preserves the feasible set. -/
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

variable (f : Profile) (c : Rim.Arc) (h : MaterialConditions r w S)
variable (m : Models r) (s : Gauge (scene f c h m)) (a : ℝ)

variable {A V : Set Plane} {v : Models r} (H : Sharp v A V a m)
variable (hg : gain f c h m s ≠ 0)
include H hg

theorem mixed_interval :
    compatibleRates f c h m (tolerance f c h m s a) (triangle (hidden r) a)
      {shifted f c h m s a} = clipped m a := by
  have hw := H.positiveWidth
  have hr := (calibrated f c h m s a H.small hg).2.2
  ext q
  constructor
  · rintro ⟨hm,hz⟩
    have ha := hz _ rfl
    rw [hr] at ha
    exact ⟨lower_three H q hm,ha.2⟩
  intro hq
  refine ⟨fewer_rates m (diff_subset (t := {probeAt (hidden r) a .D})) ?_,?_⟩
  · rw [(H.iff_all _ subset_union_right).mpr Subset.rfl,band,←H.same]
    exact ⟨hq.1,hq.2.trans_lt (by linarith)⟩
  rintro _ (rfl : _ = _)
  rw [hr]
  exact ⟨(show Rail.Stability.heat m - 5/4 * width r a <
    Rail.Stability.heat m - width r a by linarith).le.trans hq.1.le,hq.2⟩

theorem mixed_observed :
    feasibleRates f c h m (runThree f c h m s a) (perturbation f c h m s a)
      (tolerance f c h m s a) = clipped m a := by
  obtain ⟨h₁,h₂⟩ := ran_three f c h m s a H.small
  rw [read_iff f c h m _ _ (calibrated f c h m s a H.small hg).1.le,h₁,h₂]
  exact mixed_interval f c h m s a H hg

theorem mixed_irredundant {T : Set Plane} {Y : Set (Report (scene f c h m))}
    (ht : T ⊆ triangle (hidden r) a) (hy : Y ⊆ {shifted f c h m s a})
    (he : compatibleRates f c h m (tolerance f c h m s a) T Y = clipped m a) :
    T = triangle (hidden r) a ∧ Y = {shifted f c h m s a} := by
  have hw := H.positiveWidth
  have hr := (calibrated f c h m s a H.small hg).2.2
  have hT : T ⊆ targets (hidden r) a := ht.trans diff_subset
  constructor
  · refine Set.Subset.antisymm ht ?_
    rintro _ ⟨⟨i,hi,rfl⟩,hd⟩
    by_contra hn
    have hi' : i ≠ .D := by rintro rfl; exact hd rfl
    have hq := (H.loss T (hT.trans subset_union_right) i hi hn).1
    have hd' : excursion v a i ∈ clipped m a := by
      rw [←he]
      refine ⟨hq,fun z hz => ?_⟩
      obtain rfl : z = shifted f c h m s a := hy hz
      rw [hr,excursion,if_neg hi',←H.same]
      constructor <;> linarith
    rw [excursion,if_neg hi',←H.same,clipped,mem_Ioc] at hd'
    linarith only [hd'.1,hw]
  refine Set.Subset.antisymm hy (singleton_subset_iff.mpr ?_)
  by_contra hn
  let q := Rail.Stability.heat m + 3/4 * width r a
  have hq : q ∈ rates m (targets (hidden r) a) := by
    rw [(H.iff_all _ subset_union_right).mpr Subset.rfl,band,←H.same]
    unfold q
    constructor <;> linarith
  have hx : q ∈ clipped m a := by
    rw [←he]
    refine ⟨fewer_rates m hT hq,fun z hz => ?_⟩
    obtain rfl : z = shifted f c h m s a := hy hz
    exact (hn hz).elim
  change Rail.Stability.heat m + 3/4 * width r a ∈ _ at hx
  linarith only [hx.2,hw]

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.mixed_interval
#print axioms Kasumi.Impact.Atlas.ArcObserver.mixed_observed
#print axioms Kasumi.Impact.Atlas.ArcObserver.mixed_irredundant
