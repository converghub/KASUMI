import free_geometry
import free_benchmark

/-! Three questions about the same material balance. Initial velocities are
tested for persistence, accelerating competitors are admitted for the drift
uniqueness theorem, and one gas-water interface attains the grid bound. -/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled hiding elastic
open Set MeasureTheory

variable {m : Motion} {v : Vec → Vec} {b : Body} {c T : ℝ}

/-- Failure of the initial gradient test forces a velocity change on
every positive time interval of any solution with these initial data. -/
theorem must_change (hv : ContDiff ℝ 1 v) (hT : 0 < T) (h : m.Balance b c T 0)
    (hs : ∀ x ∈ b.region, m.pos 0 x = x) (hu : EqOn (m.vel 0) v b.region)
    (hn : ¬Compatible v b c) :
    ∃ t ∈ Ioc 0 T, ∃ x ∈ b.region, m.vel t x ≠ v x := by
  obtain ⟨u,hu',hw⟩ := initial_window c
  have hs' (t) (ht : t ∈ Icc 0 (min T u)) : t ∈ Icc 0 T :=
    ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  have hk : m.Balance b c (min T u) 0 :=
    ⟨fun s hm => h.regular s (hs' _ hm),fun s hm => h.mass s (hs' _ hm),
      fun s hm => h.momentum s (hs' _ hm),fun s hm => h.energy s (hs' _ hm)⟩
  by_contra! he
  apply hn
  apply compatible_necessary hv (lt_min hT hu') (hw _ ⟨(lt_min hT hu').le,min_le_right _ _⟩) hk hs
  intro s ht
  rcases ht.1.eq_or_lt with ha|ha
  · rw [← ha]; exact hu
  · exact fun x hx => he s ⟨ha,(hs' s ht).2⟩ x hx

/-- The existence direction needs only almost-everywhere vanishing of
the drift gradient on the shear measure. Uniqueness uses a neighbourhood. -/
theorem flight_iff {d : Drift} (hT : 0 < T) (hp : 0 < dilation c T) :
    (d.flight c).Flow b d c T ↔ ∀ᵐ x ∂b.shear, spatial d.U x = 0 :=
  ⟨fun h => Drift.straight_necessary h.toBalance hT hp,
    fun he => d.flight_flow b c T he fun _ => positive_before hp⟩

/-- The solution and the error witness concern one and the same
material label on the common boundary of gas and liquid. -/
theorem interface_certificate :
    ∃ m : Motion, m.Flow Benchmark.box Grid.bend 1 (1/2) ∧
      let x := Benchmark.point 0 (1/16)
      let l := Grid.reconstruct 0 (1/8) 1
      m.pos (1/2) x ∈ frontier (m.pos (1/2) '' Benchmark.box.liquid) ∩
        frontier (m.pos (1/2) '' Benchmark.box.gas) ∧
      volume (m.pos (1/2) '' Benchmark.box.solid) =
        ENNReal.ofReal (27/8) * volume Benchmark.box.solid ∧
      ‖l.pos (1/2) x - m.pos (1/2) x‖ = 1/512 ∧
      ‖l.vel (1/2) x - m.vel (1/2) x‖ = 1/256 := by
  obtain ⟨m,h⟩ := Benchmark.exists_run
  refine ⟨m,h,?_,Benchmark.measured h⟩
  have ha : Benchmark.box.liquid ⊆ Benchmark.box.region := fun _ q => q.1.1
  have hb : Benchmark.box.gas ⊆ Benchmark.box.region := diff_subset
  rw [(h.transported (Grid.bend_quiet Benchmark.submerged)
    (right_mem_Icc.mpr (by norm_num)) (by norm_num [dilation]) ha hb).2.1]
  exact mem_image_of_mem _ (Benchmark.waterline (by norm_num [abs_le]))

end Kasumi.FreeBoundary
end
#print axioms Kasumi.FreeBoundary.must_change
#print axioms Kasumi.FreeBoundary.flight_iff
#print axioms Kasumi.FreeBoundary.interface_certificate
