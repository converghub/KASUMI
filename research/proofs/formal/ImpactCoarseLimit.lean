import ImpactCoarseMesh

/-! Pointwise-in-time consistency of the *projection*, including both
collisions and all release branches. This does not assert convergence of
a semidiscrete evolution or an iterative method. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Filter Finset
open scoped Topology

variable (d : Setup) {S : Stack} (w : Window S)
  {J : ℕ → Type*} [∀ n, Fintype (J n)] (G : ∀ n, Mesh (J n))

theorem stream_limit (h : S.Oriented) {t : ℝ} (ht : t ∈ Set.Icc w.start w.finish)
    (htags : ∀ n i, (G n).tag i ∈ footprint w.left w.right)
    (hg : Shrinks G (domain w)) (i : Stream) :
    Tendsto (fun n => ∑ j, hidden (streams d w t i) (pieces (G n) (domain w) j))
      atTop (𝓝 0) := by
  have hq := actual_moments d w i.1 i.2 h ht
  have hs : ∀ᵐ p ∂domain w, p ∈ footprint w.left w.right :=
    ae_restrict_mem measurableSet_Icc
  have hv (k : Axis) := actual_velocity d w i.1 i.2 h ht k
  have he := tendsto_finset_sum (a := fun _ : Axis => (0 : ℝ)) univ (fun k _ =>
    variance_vanishes G hq hs htags hg k (hv k).1 (hv k).2)
  rw [sum_const_zero] at he
  exact Tendsto.congr (fun _ => sum_comm) he

theorem bias_limit (h : S.Oriented) {t : ℝ} (ht : t ∈ Set.Icc w.start w.finish)
    (htags : ∀ n i, (G n).tag i ∈ footprint w.left w.right)
    (hg : Shrinks G (domain w)) :
    Tendsto (fun n => projectionBias d w (pieces (G n) (domain w)) t) atTop (𝓝 0) := by
  have he := tendsto_finset_sum (a := fun _ : Stream => (0 : ℝ)) univ (fun i _ =>
    stream_limit d w G h ht htags hg i)
  rw [sum_const_zero] at he
  exact Tendsto.congr (fun _ => sum_comm) he

theorem storage_limit (h : S.Oriented) {t : ℝ} (ht : t ∈ Set.Icc w.start w.finish)
    (htags : ∀ n i, (G n).tag i ∈ footprint w.left w.right)
    (hg : Shrinks G (domain w)) :
    Tendsto (fun n => coarseStorage d w (pieces (G n) (domain w)) t)
      atTop (𝓝 (stored d w t)) := by
  have he := (bias_limit d w G h ht htags hg).add_const (stored d w t)
  rw [zero_add] at he
  exact Tendsto.congr (fun n => (eq_sub_iff_add_eq.mp
    (error_at d w _ h (partition (G n) (domain w)) ht).1.symm)) he

theorem shift_limit (h : S.Oriented)
    (htags : ∀ n i, (G n).tag i ∈ footprint w.left w.right)
    (hg : Shrinks G (domain w)) :
    Tendsto (fun n => shift d w (pieces (G n) (domain w))) atTop (𝓝 0) := by
  have he := bias_limit d w G h ⟨(ordered_time w).le,le_rfl⟩ htags hg
  have ha := bias_limit d w G h ⟨le_rfl,(ordered_time w).le⟩ htags hg
  simpa only [sub_zero] using he.sub ha

theorem heating_limit (h : S.Oriented)
    (htags : ∀ n i, (G n).tag i ∈ footprint w.left w.right)
    (hg : Shrinks G (domain w)) :
    let m := Solution.ledger d w
    Tendsto (fun n => coarseStorage d w (pieces (G n) (domain w)) w.finish -
      coarseStorage d w (pieces (G n) (domain w)) w.start + m.exterior - m.work)
      atTop (𝓝 (∑ i, Solution.heating d w ones i)) := by
  intro m
  have he := (shift_limit d w G h htags hg).const_add (∑ i, Solution.heating d w ones i)
  rw [add_zero] at he
  exact Tendsto.congr (fun n => (heat_reading d w _ h (partition (G n) (domain w))).symm) he

/-- A sequence of schemes has vanishing spatial error precisely when
its two discrepancies with the calorically corrected projections agree
asymptotically. Neither the mesh nor the trial needs to be nested. -/
theorem spatial_criterion (h : S.Oriented)
    (htags : ∀ n i, (G n).tag i ∈ footprint w.left w.right)
    (hg : Shrinks G (domain w))
    {F P A : Type*} [Fintype F] [Fintype P] [Fintype A]
    {g : P → StiffPhase.EOS} {M : ∀ n, CompareFV.Scheme (J n) F P A}
    {q : ∀ n, ℝ → FaceHeat.State (J n) P A} {t : ℕ → ℕ → ℝ}
    {v z : ∀ n, ℕ → FaceHeat.State (J n) P A} {N : ℕ → ℕ}
    (tr : ∀ n, CompareFV.Trial g (M n) (q n) (t n) (v n) (z n) (N n) w.start w.finish) :
    Tendsto (fun n => Balance.allocation (M n) (q n) (t n) (v n) (z n) (N n)
      w.start w.finish (Solution.ledger d w) 5) atTop (𝓝 0) ↔
    Tendsto (fun n => mismatch d w (pieces (G n) (domain w)) (q n) w.finish -
      mismatch d w (pieces (G n) (domain w)) (q n) w.start) atTop (𝓝 0) := by
  have hs := shift_limit d w G h htags hg
  have he (n : ℕ) := (signed_space d w _ h (partition (G n) (domain w)) (tr n)).1
  constructor
  · intro hp
    have hb := hp.sub hs
    rw [sub_zero] at hb
    exact Tendsto.congr (fun n => by rw [he n,add_sub_cancel_left]) hb
  intro hp
  have hb := hs.add hp
  rw [add_zero] at hb
  exact Tendsto.congr (fun n => (he n).symm) hb

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.stream_limit
#print axioms Kasumi.Impact.Coarse.bias_limit
#print axioms Kasumi.Impact.Coarse.storage_limit
#print axioms Kasumi.Impact.Coarse.shift_limit
#print axioms Kasumi.Impact.Coarse.heating_limit
#print axioms Kasumi.Impact.Coarse.spatial_criterion
