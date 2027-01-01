import continuum_radius
import grid_continuum

/-! A validated ledger and a single class of moving continuum states.
No fixed-point iteration or uniqueness is required for the enclosure. -/
noncomputable section
namespace Kasumi.Grid.Transfer
open General Coupled Validation MeasureTheory Metric Continuum
open scoped ENNReal
variable {C : Type} {B E I J A D : Type*}
  [MeasurableSpace E] [Fintype C] [Fintype I] [MetricSpace B]
  [MeasurableSpace A] [MeasurableSpace D]
  {P : Validation.Problem B C E I J} {a : B} {r : ℝ}
  {S : Set B} {parcel : Material.Parcel B C I}
  {φ : Scalar} {W : Set X} {m : Moving.Chart B C} {L H : ℝ}
  {μ : Heat.Samples C A D} {Y : Heat.Coordinates C E A D} {δ : Heat.Tol C I A D}
  {x₀ a₀ : Ledger} {ε b : ℝ} {e : Readouts} {same : Bool}

/- All admissible roots, including distinct branches, obey the same
grid-centred inequalities. The material equations are among the residual
tests. The volume budget allows motion of discontinuities. -/
set_option maxRecDepth 4096 in
theorem every
    (hl : Ledger.Valid x₀ a₀ ε b e same)
    (ad : Continuum.Admissible S (Material.attach P parcel))
    (reg : ∀ x ∈ S, Material.Regular P parcel x)
    (conf : Confined S (Material.attach P parcel).residual)
    (fe : Feasible S (Material.attach P parcel).residual)
    (hr : Radius S (Material.attach P parcel).residual a r)
    (w : Validation.Window P a r φ μ Y δ)
    (hw : MeasurableSet W) (hf : volume W ≠ ⊤) (hs : Function.support φ ⊆ W)
    (g : Moving.Stable a r W m)
    (v : Moving.FieldControl (volume.restrict W) id m P.field a r L H)
    (hm : ∀ z ∈ closedBall a r,
      AEStronglyMeasurable (Moving.eulerian (P.field z)) (volume.restrict W)) :
    0 < volume W ∧ (∃ x ∈ S, (Material.attach P parcel).Exact x) ∧
    ∀ x ∈ S, (Material.attach P parcel).Exact x →
      dist x a < r ∧ Material.Physical P parcel x ∧
      (∀ mask : General.Window.Mask C I, General.Window.System (P.field x) mask φ) ∧
      (Compatible (P.field x) → WeakSystem (P.field x) φ) ∧
      (let β := Heat.budget μ Y (P.field a) φ δ
       let d := translate x₀.readouts (Heat.net (P.field x) φ)
       (∀ i, physical i → 0 ≤ (P.field x).eight φ d i) ∧
       (∑ i, (P.field x).eight φ d i) = a₀.readouts.stopped ∧
       Heat.Gap (physicalLoad (P.field x) φ).total a₀.target.total
         (totalWidth (P.field a) φ β a₀) ∧
       (∀ i, Heat.Gap ((P.field x).eight φ d i) (a₀.values i) (widths (P.field a) φ β a₀ e i))) ∧
      ∀ k : ℕ, 0 < k → ∀ F : X → Moving.Values I,
      let err := Moving.eulerian (P.field x) - F
      let center := Moving.eulerian (P.field a) - F
      MemLp center k (volume.restrict W) →
      MemLp err k (volume.restrict W) ∧ eLpNorm err k (volume.restrict W) ≤
        Moving.budget k (L*r) H (volume W) (min (volume W) (m.plan a r).cost) ^ (1/(k : ℝ)) +
          eLpNorm center k (volume.restrict W) := by
  obtain ⟨z,hz,he⟩ := (Continuum.exists_iff ad conf).mpr fe
  have bound : ∀ x ∈ S, (Material.attach P parcel).Exact x → dist x a < r :=
    fun _ hx h => radius_sound hr hx ((rows_exact ad hx).mp h)
  obtain ⟨y,hy⟩ := w.active
  have ht := w.test z (mem_closedBall.mpr (bound z hz he).le)
  have ho : IsOpen (Function.support φ) := ht.smooth.continuous.isOpen_support
  refine ⟨(ho.measure_pos volume ⟨y,hy.ne'⟩).trans_le (measure_mono hs),⟨z,hz,he⟩,?_⟩
  intro x hx h
  have hi := mem_closedBall.mpr (bound x hx h).le
  have phys := Material.realize (reg x hx) h (ad.visible x hx) (ad.domain x hx)
  have sol := phys.exact.1
  obtain ⟨Z,hZ⟩ := w.inputs x hi
  have t := w.test x hi
  have ok := w.finite x hi
  have ha := Heat.integrated hZ (Heat.readable_of_regular sol.regular t ok) w.readable w.payable
  refine ⟨bound x hx h,phys,fun mask => General.Window.system mask sol t,
    fun c => weak_system sol c t ok,?_,?_⟩
  · dsimp only
    refine ⟨physical_sign sol w.nonnegative _,?_⟩
    rw [aligned sol t ok,Ledger.sum]
    exact ⟨hl.stop,total ha _,lifted ha hl⟩
  intro k hk F
  dsimp only
  intro hF
  have f := g.lp hw hf v hm hi hk
  exact field_discrepancy hk f.1 hF f.2

end Kasumi.Grid.Transfer
end
#print axioms Kasumi.Grid.Transfer.every
