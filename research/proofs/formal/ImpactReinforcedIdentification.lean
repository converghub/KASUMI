import ImpactReinforcedSweep
import ImpactReinforcedSpectrum

/-! Exact pressure measurements on a set of volumes identify the
normal response precisely at its accumulation points. At an isolated
volume the entire admissible open ray remains, even if all neighboring
measurements away from the two shock volumes include the full germ. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig)

variable {V : Set ℝ} {τ z : ℝ} {f : ℝ → ℝ}

theorem limit_curvature (ha : Accumulates V τ) (hf : SecondAt f τ z)
    (hτ : HasDerivAt f 0 τ) (h : ∀ a ∈ V, HasDerivAt f 0 a) : z = 0 := by
  have hu : UniqueDiffWithinAt ℝ V τ := uniqueDiffWithinAt_iff_accPt.mpr
    (accPt_principal_iff_nhdsWithin.mpr (mem_closure_iff_nhdsWithin_neBot.mp ha))
  have hz : HasDerivWithinAt (deriv f) 0 V τ :=
    (hasDerivWithinAt_const τ V (0:ℝ)).congr (fun x hx => (h x hx).deriv) hτ.deriv
  exact (hf.2.hasDerivWithinAt.derivWithin hu).symm.trans (hz.derivWithin hu)

theorem swept_cluster (r : Rig) (M : ℝ) {q : Rig} (hq : Family r q) (j : Bool) :
    Accumulates (swept r M) (site q j) := by
  have h₀ : lowest r < site q j := by
    rw [site_family r hq]
    apply mul_lt_mul_of_pos_left _ (inv_pos.mpr (r.material true).density)
    cases j
    · exact (Rail.stretch_range _).2
    have he := (Rail.stretch_compressed (q.material true) q.o.rise).1
    rwa [(q.fits true).r,hq.2] at he
  have h₁ : site q j ≤ site r false := by
    rw [site_family r hq]
    exact mul_le_of_le_one_right (inv_pos.mpr (r.material true).density).le (phase_stretch q j).2
  rw [Accumulates,swept_eq]
  apply closure_mono (s := Ioo (lowest r) (site q j))
  · exact fun _ hx => ⟨⟨hx.1,hx.2.trans_le h₁⟩,hx.2.ne⟩
  rw [closure_Ioo h₀.ne]
  exact ⟨h₀.le,le_rfl⟩

variable {r : Rig} {S : Material} {w ε m : ℝ} {Q : Bool → ℝ}

theorem recovered (h : Twin r w S) (ha : AxialData r S f Q m)
    (hF : ContDiff ℝ 2 f) (hV : ∀ τ ∈ V ∪ sites r, HasDerivAt f 0 τ) :
    Identified r V Q := by
  intro j hj
  have hx : station r ∈ Rail.domain r.d :=
    (rail_window (r := r)).inside (Rail.contains (window_pos r) (by norm_num) (by norm_num))
  have hy := (station_solid r).le
  have hz := smooth_second (hF.contDiffAt (x := site r j))
  have he := limit_curvature hj hz (hV _ (.inr ⟨j,rfl⟩)) (fun _ h₀ => hV _ (.inl h₀))
  rw [←ha.readings j false _ hx hy,(axial_rates j false h hz hx hy).1,he]
  rfl

theorem sweeps_recover (h : Twin r w S) (ha : AxialData r S f Q m) (M : ℝ)
    (hF : ContDiff ℝ 2 f) (hV : ∀ τ ∈ swept r M ∪ sites r, HasDerivAt f 0 τ) :
    Q = uncorrected r :=
  funext fun j => recovered h ha hF hV j (swept_cluster r M (family_self r) j)

theorem spectrum_identified (hε : 0 < ε) :
    (∃ w S f m, Twin r w S ∧ PreservedVolumes r V ε f ∧ AxialData r S f Q m) ↔
      (∀ j, relaxationGap r j < Q j) ∧ Identified r V Q := by
  constructor
  · rintro ⟨_,_,_,_,h,hv,ha⟩
    have hc : ContDiff ℝ 2 _ :=
      hv.small.smooth.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    exact ⟨spectrum_necessary h ha hc,recovered h ha hc (fun _ ht => (hv.measured _ ht).2)⟩
  rintro ⟨hq,hi⟩
  obtain ⟨g,hg,ht⟩ := choose_chart_when hi hε
  let w := max (weight r) (chartWeight r (commonFloor r Q))
  have h := homogeneous r w (le_max_left _ _)
  exact ⟨w,material r w,g,_,h,hg,spectrum_sufficient hq h (le_max_right _ _) ht⟩

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.limit_curvature
#print axioms Kasumi.Impact.Atlas.Reinforced.swept_cluster
#print axioms Kasumi.Impact.Atlas.Reinforced.recovered
#print axioms Kasumi.Impact.Atlas.Reinforced.sweeps_recover
#print axioms Kasumi.Impact.Atlas.Reinforced.spectrum_identified
