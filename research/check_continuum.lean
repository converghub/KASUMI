import continuum_result

/-! Use a checked KASUMI-GRID 4 frame. The five extra prices must cover the
continuum budgets *and* the differences from its rational centres. The last
three widths can then be computed using only archived rational numbers. -/
namespace Kasumi.Grid.Transfer
open General Coupled Validation MeasureTheory Metric Continuum
open scoped ENNReal

def exported (bars : Fin 8 → ℚ) (price : Fin 5 → ℚ) : Fin 8 → ℚ :=
  ![price 0,price 1,price 2,price 3,price 4,bars 6 - bars 7 + ∑ i, price i,bars 6,bars 7]

variable {C : Type} {B E I J A D : Type*}
  [MeasurableSpace E] [Fintype C] [Fintype I] [MetricSpace B]
  [MeasurableSpace A] [MeasurableSpace D]
  {P : Validation.Problem B C E I J} {a : B} {r : ℝ}
  {S : Set B} {parcel : Material.Parcel B C I}
  {φ : Scalar} {W : Set X} {m : Moving.Chart B C} {L H : ℝ}
  {μ : Heat.Samples C A D} {Y : Heat.Coordinates C E A D} {δ : Heat.Tol C I A D}

theorem outward (s : Readout) (bits : ℕ) (hg : s.check = true) (price : Fin 5 → ℚ)
    {p : Flow C E I} {β : Heat.Budget}
    (h : ∀ i : Fin 5, discrepancy p φ β s.ledger i.castSucc ≤ (price i : ℝ)) (j : Fin 8) :
    widths p φ β s.ledger s.widths j ≤ (exported (s.bars bits) price j : ℝ) := by
  have ok := s.check_iff.mp hg
  have space := s.spaceBar_le bits ok
  have time := s.solverBar_le bits ok
  fin_cases j
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · change s.widths.space + totalWidth p φ β s.ledger ≤
      ((s.spaceBar bits + s.solverBar bits - s.solverBar bits + ∑ i, price i : ℚ) : ℝ)
    rw [add_sub_cancel_right,Rat.cast_add,Rat.cast_sum]
    exact add_le_add space (Finset.sum_le_sum fun i _ => h i)
  · change s.widths.time + s.widths.space ≤ ((s.spaceBar bits + s.solverBar bits : ℚ) : ℝ)
    rw [Rat.cast_add,add_comm]
    exact add_le_add space time
  · exact time

open Integer.Sparse

/- A checked frame supplies the two paths and all three numerical terms.
The conditions for continuum enclosure remain explicit and independently
testable. The Eulerian comparison G can be any measurable reconstruction
whose difference from the chart centre is in the stated space. -/
set_option maxRecDepth 4096 in
theorem from_archive {M : Model} {U : Incident.Units} {K N n : ℕ}
    (z : Archive M U K) (hc : M.check = true) (tank : Tank)
    (hp : z.check N = true) (ht : z.geometry tank N = true) (hn : n ≤ N)
    (hg : (z.frame (z.timeline N) n).reading.check = true)
    (price : Fin 5 → ℚ)
    (cost : ∀ i : Fin 5, discrepancy (P.field a) φ (Heat.budget μ Y (P.field a) φ δ)
      (z.frame (z.timeline N) n).reading.ledger i.castSucc ≤ (price i : ℝ))
    (ad : Continuum.Admissible S (Material.attach P parcel))
    (reg : ∀ x ∈ S, Material.Regular P parcel x)
    (conf : Confined S (Material.attach P parcel).residual)
    (fe : Feasible S (Material.attach P parcel).residual)
    (hr : Radius S (Material.attach P parcel).residual a r)
    (w : Validation.Window P a r φ μ Y δ)
    (hw : MeasurableSet W) (hf : volume W ≠ ⊤) (hs : Function.support φ ⊆ W)
    (g : Moving.Stable a r W m)
    (v : Moving.FieldControl (volume.restrict W) id m P.field a r L H)
    (hm : ∀ u ∈ closedBall a r,
      AEStronglyMeasurable (Moving.eulerian (P.field u)) (volume.restrict W)) :
    ∃ X₁ Y₁, z.System hc tank N X₁ Y₁ ∧ 0 < volume W ∧
    (∃ x ∈ S, (Material.attach P parcel).Exact x) ∧
    ∀ x ∈ S, (Material.attach P parcel).Exact x →
      Material.Physical P parcel x ∧
      (∀ mask : General.Window.Mask C I, General.Window.System (P.field x) mask φ) ∧
      (let s := (z.frame (z.timeline N) n).reading
       let exact := (z.run hc).exactLedger (M.dense hc).mesh X₁ Y₁ n
       let y := (P.field x).eight φ (translate exact.readouts (Heat.net (P.field x) φ))
       (∀ i, physical i → 0 ≤ y i) ∧ (∑ i, y i) = (s.stopped : ℝ) ∧
       ∀ i, |y i - (s.values i : ℝ)| ≤ (exported (s.bars z.settings.bits) price i : ℝ)) ∧
      ∀ k : ℕ, 0 < k → ∀ G : X → Moving.Values I,
      let err := Moving.eulerian (P.field x) - G
      let center := Moving.eulerian (P.field a) - G
      MemLp center k (volume.restrict W) →
      MemLp err k (volume.restrict W) ∧ eLpNorm err k (volume.restrict W) ≤
        Moving.budget k (L*r) H (volume W) (min (volume W) (m.plan a r).cost) ^ (1/(k : ℝ)) +
          eLpNorm center k (volume.restrict W) := by
  obtain ⟨X₁,Y₁,system⟩ := z.coupled hc tank hp ht
  obtain ⟨win,existsState,all⟩ := every (system.outputs n hn).transfer
    ad reg conf fe hr w hw hf hs g v hm
  refine ⟨X₁,Y₁,system,win,existsState,?_⟩
  intro x hx h
  obtain ⟨_,phys,weak,_,⟨signs,sum,_,bounds⟩,lp⟩ := all x hx h
  refine ⟨phys,weak,⟨signs,sum,?_⟩,lp⟩
  intro i
  rw [Readout.values_eq]
  exact le_trans (bounds i) (outward _ _ hg price cost i)

end Kasumi.Grid.Transfer

#print axioms Kasumi.Grid.Transfer.outward
#print axioms Kasumi.Grid.Transfer.from_archive
