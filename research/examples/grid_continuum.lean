import grid_coupled
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Conditional transfer of a coupled eight-entry report to a validated weak continuum chart. The added interval includes both centre mismatch and the moving-window cost. -/
noncomputable section

namespace Kasumi.Grid
open General Coupled Validation MeasureTheory Metric
open scoped ENNReal
namespace Transfer
variable {C : Type} {B E I J A D : Type*}
  [MeasurableSpace E] [Fintype C] [Fintype I] [MetricSpace B]
  [MeasurableSpace A] [MeasurableSpace D]
  {P : Validation.Problem B C E I J} {a x : B} {T : B → B} {n : ℕ} {r s q : ℝ}
  {φ : Scalar} {W : Set X} {m : Moving.Chart B C} {L H : ℝ}
  {μ : Heat.Samples C A D} {Y : Heat.Coordinates C E A D} {δ : Heat.Tol C I A D}
  {p v : Flow C E I} {d : Readouts} {β : Heat.Budget}
def extract (z : Fin 6 → ℝ) : HeatLoad :=
  ⟨z 0, ![z 1,z 2,z 3,z 4]⟩

def physicalLoad (p : Flow C E I) (φ : Scalar) : HeatLoad :=
  extract (Heat.components p φ)

def translate (d : Readouts) (v : ℝ) : Readouts :=
  ⟨d.space-v,d.time-v,d.stopped-v⟩

theorem physical_total (z : Fin 6 → ℝ) :
    (extract z).total = ∑ i : Fin 5, z i.castSucc := by
  simp [HeatLoad.total,extract,Fin.sum_univ_succ]

theorem shift (z : Fin 6 → ℝ) (d : Readouts) :
    Heat.assemble z (translate d (∑ i, z i)) = (Ledger.mk (extract z) d).values := by
  funext i
  fin_cases i <;> simp [translate,Heat.assemble,Ledger.values,HeatLoad.six,extract,
    HeatLoad.total,Fin.sum_univ_succ]
  ring

/-- Read all three levels in units of irreversible energy. The outflow
and reversible-work offset cancels on the last two differences. -/
theorem aligned (hp : Solution p) (ht : Test p.geo.zone φ) (hf : FiniteHeat p φ) (d : Readouts) :
    p.eight φ (translate d (Heat.net p φ)) =
      (Ledger.mk (physicalLoad p φ) d).values := by
  rw [Heat.assemble_flow,← Heat.component_balance hp ht hf]
  exact shift _ _

def discrepancy (v : Flow C E I) (φ : Scalar) (β : Heat.Budget) (l : Ledger) (i : Fin 6) :=
  β.six i + |Heat.components v φ i - l.target.six i|

def totalWidth (v : Flow C E I) (φ : Scalar) (β : Heat.Budget) (l : Ledger) :=
  ∑ i : Fin 5, discrepancy v φ β l i.castSucc

def widths (v : Flow C E I) (φ : Scalar) (β : Heat.Budget) (l : Ledger)
    (e : Readouts) : Fin 8 → ℝ :=
  let w := discrepancy v φ β l
  ![w 0,w 1,w 2,w 3,w 4, e.space + totalWidth v φ β l, e.time+e.space,e.time]

end Transfer

end Kasumi.Grid

namespace Kasumi.Grid
open General Coupled Validation MeasureTheory Metric
open scoped ENNReal
namespace Transfer
variable {C : Type} {B E I J A D : Type*}
  [MeasurableSpace E] [Fintype C] [Fintype I] [MetricSpace B]
  [MeasurableSpace A] [MeasurableSpace D]
  {P : Validation.Problem B C E I J} {a x : B} {T : B → B} {n : ℕ} {r s q : ℝ}
  {φ : Scalar} {W : Set X} {m : Moving.Chart B C} {L H : ℝ}
  {μ : Heat.Samples C A D} {Y : Heat.Coordinates C E A D} {δ : Heat.Tol C I A D}
  {p v : Flow C E I} {d : Readouts} {β : Heat.Budget}
variable {x₀ a₀ : Ledger} {ε b : ℝ} {e : Readouts} {same : Bool}

theorem first_five (a₀ : Ledger) :
    (∑ i : Fin 5, a₀.target.six i.castSucc) = a₀.target.total := by
  simp [HeatLoad.six,HeatLoad.total,Fin.sum_univ_succ]

theorem component (hc : Heat.Channels p v φ φ β) (a₀ : Ledger) (i : Fin 6) :
    Heat.Gap (Heat.components p φ i) (a₀.target.six i) (discrepancy v φ β a₀ i) :=
  (hc.component i).chain (le_refl _)

theorem total (hc : Heat.Channels p v φ φ β) (a₀ : Ledger) :
    Heat.Gap (physicalLoad p φ).total a₀.target.total (totalWidth v φ β a₀) := by
  rw [physicalLoad, physical_total, ← first_five a₀]
  exact Heat.sum_gap Finset.univ fun i => component hc a₀ i.castSucc

theorem lifted (hc : Heat.Channels p v φ φ β) (hl : Ledger.Valid x₀ a₀ ε b e same) (i : Fin 8) :
    Heat.Gap ((Ledger.mk (physicalLoad p φ) x₀.readouts).values i) (a₀.values i)
      (widths v φ β a₀ e i) := by
  fin_cases i
  · exact component hc a₀ 0
  · exact component hc a₀ 1
  · exact component hc a₀ 2
  · exact component hc a₀ 3
  · exact component hc a₀ 4
  · exact hl.readings.space.add (total hc a₀).neg
  · exact hl.readings.time.sub hl.readings.space
  · have u := hl.readings.stopped.sub hl.readings.time
    rw [hl.exact_stop,zero_add] at u
    exact u

end Transfer

end Kasumi.Grid

namespace Kasumi.Grid
open General Coupled Validation MeasureTheory Metric
open scoped ENNReal
namespace Transfer
variable {C : Type} {B E I J A D : Type*}
  [MeasurableSpace E] [Fintype C] [Fintype I] [MetricSpace B]
  [MeasurableSpace A] [MeasurableSpace D]
  {P : Validation.Problem B C E I J} {a x : B} {T : B → B} {n : ℕ} {r s q : ℝ}
  {φ : Scalar} {W : Set X} {m : Moving.Chart B C} {L H : ℝ}
  {μ : Heat.Samples C A D} {Y : Heat.Coordinates C E A D} {δ : Heat.Tol C I A D}
  {p v : Flow C E I} {d : Readouts} {β : Heat.Budget}
open scoped ENNReal
theorem field_discrepancy {Z : Type*} [NormedAddCommGroup Z] {U V D : X → Z} {k : ℕ}
    {b : ℝ≥0∞} (hk : 0 < k) (hn : MemLp (U-V) k (volume.restrict W))
    (hm : MemLp (V-D) k (volume.restrict W))
    (he : eLpNorm (U-V) k (volume.restrict W) ≤ b) :
    MemLp (U-D) k (volume.restrict W) ∧
    eLpNorm (U-D) k (volume.restrict W) ≤ b + eLpNorm (V-D) k (volume.restrict W) := by
  rw [← sub_add_sub_cancel U V D]
  have h1 : (1:ℝ≥0∞) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hk
  exact ⟨hn.add hm,(eLpNorm_add_le hn.1 hm.1 h1).trans (add_le_add_right he _)⟩

variable {x₀ a₀ : Ledger} {ε b : ℝ} {e : Readouts} {same : Bool}

/- Conditional continuum transfer. Validation of the continuum chart,
the contraction and the reconstruction on its ball is additional data.
The price of changing centres is explicit both in the field estimate
and in each channel. All conclusions concern the same weak solution. -/
set_option maxRecDepth 4096 in
theorem continuum [CompleteSpace B]
    (hl : Ledger.Valid x₀ a₀ ε b e same)
    {K : Validation.Row C E I ⊕ J → ℝ} (h : Block T a n r s q)
    (hb : Bounds P T a r K) (cs : Consistent P T a s)
    (w : Validation.Window P a r φ μ Y δ)
    (hw : MeasurableSet W) (hf : volume W ≠ ⊤) (hs : Function.support φ ⊆ W)
    (g : Moving.Stable a r W m)
    (v : Moving.FieldControl (volume.restrict W) id m P.field a r L H)
    (hm : ∀ z ∈ closedBall a r,
      AEStronglyMeasurable (Moving.eulerian (P.field z)) (volume.restrict W)) :
    0 < volume W ∧ ∃ x, Enclosed P T a n r s q x ∧
      (∀ mask : General.Window.Mask C I, General.Window.System (P.field x) mask φ) ∧
      (Compatible (P.field x) → WeakSystem (P.field x) φ) ∧
      (let β := Heat.budget μ Y (P.field a) φ δ
       let d := translate x₀.readouts (Heat.net (P.field x) φ)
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
  have he := And.intro hl.readings.space.nonnegative
    (And.intro hl.readings.time.nonnegative hl.readings.stopped.nonnegative)
  obtain ⟨hv,x,u,t,f⟩ := validate_lp h hb cs w
    (translate a₀.readouts (Heat.net (P.field a) φ)) e he hw hf hs g v hm
  obtain ⟨Z,hZ⟩ := w.inputs x u.inside
  have sol := u.exact.1
  have ht := w.test x u.inside
  have ok := w.finite x u.inside
  have ha := Heat.integrated hZ (Heat.readable_of_regular sol.regular ht ok) w.readable w.payable
  refine ⟨hv,x,u,t.weak,t.homogeneous,?_,?_⟩
  · dsimp only
    rw [aligned sol ht ok,Ledger.sum]
    exact ⟨hl.stop,total ha _,lifted ha hl⟩
  intro k hk F
  dsimp only
  intro hF
  exact field_discrepancy hk (f k hk).1 hF (f k hk).2

end Transfer

end Kasumi.Grid

end

#print axioms Kasumi.Grid.Transfer.physical_total
#print axioms Kasumi.Grid.Transfer.shift
#print axioms Kasumi.Grid.Transfer.aligned
#print axioms Kasumi.Grid.Transfer.first_five
#print axioms Kasumi.Grid.Transfer.component
#print axioms Kasumi.Grid.Transfer.total
#print axioms Kasumi.Grid.Transfer.lifted
#print axioms Kasumi.Grid.Transfer.field_discrepancy
#print axioms Kasumi.Grid.Transfer.continuum
