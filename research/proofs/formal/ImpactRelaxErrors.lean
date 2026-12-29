import ImpactRelaxFilm
import ImpactRelaxSharp
import ImpactRelaxTime
import ImpactEight

/-! Comparison with the full encounter ledger. Coordinate 5 is the
difference between the drag-only operator and the entire caloric
storage change. It includes model reduction. Coordinates 6 and 7
are time and iteration errors for this same drag operator. -/
noncomputable section
namespace Kasumi.Impact.Relax
open Coupled CompareFV FaceHeat

variable (d : Film.Setup) {S : Stack} (p : Window S) {N : ℕ} {z : ℕ → ℝ}

def split (N : ℕ) (z : ℕ → ℝ) :=
  let u := initial d p
  Balance.allocation scheme (curve u p.start) (ticks p N) (track u (be u (step p N)))
    (track u z) N p.start p.finish (Solution.ledger d p)

theorem signed (ho : S.Oriented) (hn : 0 < N) (hz : Admissible (initial d p) z N) :
    let u := initial d p
    let h := step p N
    let x := split d p N z
    x 5 = Film.dragTotal d p - Solution.storage d p ∧
    x 6 = (decay u p.start p.finish)^2 - (be u h N)^2 ∧
    x 7 = (be u h N)^2 - (z N)^2 ∧
    x 6 + x 7 = increment (track u z) N - Film.dragTotal d p := by
  intro u h x
  have tr := film_trial d p hn hz
  obtain ⟨_,hx,hy,hz',_⟩ := Film.allocation (Solution.five d p ho) (Film.ordered_time p).le tr
  have hs := continuous_time (Film.ordered_time p).le tr.semi
  rw [matched] at hs
  rw [tr.initial.2,Solution.storage_change d p ho,←hs] at hx
  simp only [track,curve,energy,sub_sub_sub_cancel_left] at hy hz'
  refine ⟨hx,hy,hz',?_⟩
  unfold x split
  rw [hy,hz',increment_eq hz,hs]
  simp only [curve,energy,initial_decay,u]
  ring

theorem time_interval (ho : S.Oriented) (hn : 0 < N)
    (hz : Admissible (initial d p) z N) :
    let x := split d p N z
    (-(initial d p)^2) * step p N ≤ x 6 ∧ x 6 < 0 := by
  intro x
  have hu := initial_pos d p
  have hh := step_pos p hn
  have ht := (time_bound p.start hu hh N).2
  have hs := strict_time p.start hu hh hn
  have he : grid p.start (step p N) N = p.finish := finish_grid p hn
  rw [he] at ht hs
  rw [show x 6 = _ from (signed d p ho hn hz).2.1]
  exact ⟨by linarith only [ht],hs⟩

theorem iteration_interval (ho : S.Oriented) (hn : 0 < N)
    (hz : Admissible (initial d p) z N) {ε : ℝ} (hc : Capped (step p N) ε z N) :
    |split d p N z 7| ≤ heatRadius (initial d p) (step p N) ε N := by
  rw [(signed d p ho hn hz).2.2.1]
  exact heat_bound (initial_pos d p) (step_pos p hn) hz.1 hc

theorem iteration_exact (ho : S.Oriented) (hn : 0 < N)
    (hz : Admissible (initial d p) z N) :
    let h := step p N
    let e := influence h N (observed h z)
    split d p N z 7 = e * (e - 2*z N) := by
  rw [(signed d p ho hn hz).2.2.1]
  exact signed_heat (step_pos p hn) hz.1 N

theorem attained (ho : S.Oriented) (hn : 0 < N)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ initial d p) :
    IsGreatest {v | ∃ z, Admissible (initial d p) z N ∧ Capped (step p N) ε z N ∧
      v = |split d p N z 7|} (heatRadius (initial d p) (step p N) ε N) := by
  have hh := step_pos p hn
  have hu := initial_pos d p
  have hz := extremal_path hh he he' N
  refine ⟨⟨_,hz,extremal_cap _ hh he N,?_⟩,?_⟩
  · rw [(signed d p ho hn hz).2.2.1,extremal_heat hu hh he]
  rintro v ⟨z,hz,hc,rfl⟩
  exact iteration_interval d p ho hn hz hc

end Kasumi.Impact.Relax
#print axioms Kasumi.Impact.Relax.signed
#print axioms Kasumi.Impact.Relax.time_interval
#print axioms Kasumi.Impact.Relax.iteration_interval
#print axioms Kasumi.Impact.Relax.iteration_exact
#print axioms Kasumi.Impact.Relax.attained
