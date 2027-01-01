import free_geometry
import free_benchmark
import horizon_snapshot
import horizon_touch

/-! Launch, uniqueness, first contact and two sharp reconstructions for
the same three-dimensional material balance. Competitors may accelerate. -/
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

open Horizon Traction

/-- A launch test and a sharp time interval. Uniqueness on occupied labels
also holds against competitors without the single-velocity condition. -/
theorem well_posed_iff (hd : Data b c v) (hb : b.region.Nonempty) (ht : 0 ≤ T) :
    (∃ m, Admissible m b c T v ∧
      ∀ n, Evolution n b c T v → ∀ s ∈ Icc 0 T,
        EqOn (m.pos s) (n.pos s) b.region ∧ EqOn (m.vel s) (n.vel s) b.region) ↔
    0 < dilation c T ∧ Separated v b T := by
  constructor
  · rintro ⟨m,hm,_⟩
    exact (lifespan hd hb ht).mp ⟨m,hm⟩
  · intro he
    obtain ⟨m,hm⟩ := (lifespan hd hb ht).mpr he
    exact ⟨m,hm,fun _ hn _ hs => Horizon.unique hd hb hm hn hs⟩

/-- The two endpoint conventions give different answers on the same data.
The local material balances alone still allow interpenetration. -/
theorem contact_alternatives {water object : Set Vec} (hw : MeasurableSet water)
    (ho : MeasurableSet object) {M C : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hC : 0 < C) :
    let B := Boxes.body water object hw ho
    let U := M*C
    Evolution (coast (Boxes.v U)) B 0 T (Boxes.v U) ∧
    ((∃ m, Admissible m B 0 T (Boxes.v U)) ↔ T*U < 1) ∧
    ((∃ m, Boxes.Nonpenetrating m B T U) ↔ T*U ≤ 1) :=
  ⟨launch (Boxes.data hw ho _) (by simp [dilation]),Boxes.interval hw ho hT hM hC,
    Boxes.touch_interval hw ho hT (mul_nonneg hM hC.le)⟩

/-- The two transverse reconstructions reach the bound at a moving
gas-liquid interface, irrespective of which evolution is selected. -/
theorem double_shear_certificate :
    (∃ m, Evolution m testBody 1 (1/2) (Shear.v 1)) ∧
    ∀ m, Evolution m testBody 1 (1/2) (Shear.v 1) →
      let x := sample 0
      let g := Shear.reconstruct 0 (1/8) 0 (1/8) 1
      m.pos (1/2) x ∈ frontier (m.pos (1/2) '' testBody.liquid) ∩
        frontier (m.pos (1/2) '' testBody.gas) ∧
      volume (m.pos (1/2) '' testBody.solid) = ENNReal.ofReal (27/8) * volume testBody.solid ∧
      ‖g.pos (1/2) x - m.pos (1/2) x‖ = 1/512 ∧
      ‖g.vel (1/2) x - m.vel (1/2) x‖ = 1/256 :=
  ⟨⟨_,launch (Shear.data submerged 1) (by norm_num [dilation])⟩,fun _ h => sharp_demo h⟩

end Kasumi.FreeBoundary
end
#print axioms Kasumi.FreeBoundary.must_change
#print axioms Kasumi.FreeBoundary.flight_iff
#print axioms Kasumi.FreeBoundary.interface_certificate
#print axioms Kasumi.FreeBoundary.well_posed_iff
#print axioms Kasumi.FreeBoundary.contact_alternatives
#print axioms Kasumi.FreeBoundary.double_shear_certificate
