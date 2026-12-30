import ImpactDiffuseFrontTransfer
import ImpactDiffuseFrontPointwise

/-! Complete slices still leave an open set of independent heat assignments at unprobed states
on any unscanned shock. Each assignment works for all Mach numbers at the same time. -/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry

variable (D : Regime) (Q : Sweep)

theorem independent_unscanned {n : ℕ} (Y : Fin n → ℝ) (hi : Function.Injective Y)
    (hn : D.r⁻¹ ∉ slices Q (energy D)) (hp : ∀ i, hiddenState D (Y i) ∉ points Q (energy D)) :
    ∀ᶠ u : Fin n → ℝ in 𝓝 0, ∃ G, common D Q G ∧
      ∀ i, frontHeat D G (Y i) = D.heating + u i ∧
        frontWork D G (Y i) = D.work - u i := by
  let L := points Q (energy D)
  have ht : ∀ i, hiddenState D (Y i) ∉ probes (replayPoints D L) := by
    rw [(replay_data D L).2]
    exact hp
  filter_upwards [independent_heat (replayPoints D L) Y hi (open_omitted D Q)
    (fun _ => hn) ht] with u hu
  obtain ⟨G,hg,hl,hr,he⟩ := hu
  have hm := ((replies_match (replayPoints D L) G).mp hl.1).2
  rw [(replay_data D L).2] at hm
  exact ⟨G,⟨universal D hg.accounts.1.1,preserved D Q (Subset.refl _) hr hm⟩,he⟩

theorem profile_point_iff (y : ℝ) :
    (∀ G, common D Q G → frontHeat D G y = D.heating) ↔
    D.r⁻¹ ∈ slices Q (energy D) ∨ hiddenState D y ∈ points Q (energy D) := by
  constructor
  · intro h
    by_contra! hh
    have hi : Function.Injective (fun _ : Fin 1 => y) := fun _ _ _ => Subsingleton.elim _ _
    have ht : Tendsto (fun t : ℝ => fun _ : Fin 1 => t) (𝓝 0) (𝓝 0) :=
      tendsto_pi_nhds.mpr fun _ => tendsto_id
    have hm := ht.eventually (independent_unscanned D Q _ hi hh.1 (fun _ => hh.2))
    obtain ⟨d,hd,he⟩ := Metric.mem_nhds_iff.mp hm
    obtain ⟨G,hg,hg'⟩ := he (show d/2 ∈ Metric.ball (0:ℝ) d by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hd)]
      exact half_lt_self hd)
    exact (half_pos hd).ne' (add_eq_left.mp ((hg' 0).1.symm.trans (h G hg)))
  rintro (h|h) G hg
  · exact (profile_points D (((same_replies Q _ _).mp hg.2).1 _ h) y).1
  have he := (((same_replies Q _ _).mp hg.2).2 _ h).eq_of_nhds
  simp only [frontHeat,Pi.sub_apply,he,sub_self,mul_zero,sub_zero]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.independent_unscanned
#print axioms Kasumi.Impact.Atlas.DiffuseFront.profile_point_iff
