import grid_program

/-! The five heat sources and three signed reading differences use exactly the assembly of the weak continuum system. -/
noncomputable section

namespace Kasumi.Grid
open General Validation

structure HeatLoad where
  shock : ℝ
  diss : Channels

namespace HeatLoad

def total (a : HeatLoad) := a.shock + ∑ k, a.diss k

def six (a : HeatLoad) : Fin 6 → ℝ :=
  ![a.shock, a.diss 0, a.diss 1, a.diss 2, a.diss 3, -a.total]

theorem closed (a : HeatLoad) : ∑ k, a.six k = 0 := by
  simp [six,total,Fin.sum_univ_succ]
  ring

/-- shock is a lower bound. The other four channels use the joint
energy certificate from either continuous time or the midpoint solve. -/
structure Enclosed (x a : HeatLoad) (ε b : ℝ) : Prop where
  positive : 0 ≤ a.shock
  lower : a.shock ≤ x.shock
  upper : x.shock ≤ a.shock + ε
  four : LossBound x.diss a.diss b

def width (a : HeatLoad) (ε b : ℝ) := ε + bar (∑ k, a.diss k) b

namespace Enclosed
variable {x a : HeatLoad} {ε b : ℝ} (v : Enclosed x a ε b)
include v

theorem shock : Heat.Gap x.shock a.shock ε := by
  rw [Heat.Gap,abs_of_nonneg (sub_nonneg.mpr v.lower)]
  linarith only [v.upper]

theorem total : Heat.Gap x.total a.total (a.width ε b) :=
  v.shock.add v.four.total

theorem signs : 0 ≤ x.shock ∧ ∀ k, 0 ≤ x.diss k :=
  ⟨v.positive.trans v.lower,v.four.exact_nonneg⟩

end Enclosed
end HeatLoad

/-- All readings are of irreversible energy in the closed thermal
account. Load work and recoverable energy are on the mechanical side. -/
structure Ledger where
  target : HeatLoad
  readouts : Readouts

namespace Ledger
def values (a : Ledger) := Heat.assemble a.target.six a.readouts

theorem sum (a : Ledger) : ∑ k, a.values k = a.readouts.stopped := by
  rw [values,Heat.assemble_total,HeatLoad.closed,add_zero]

def uncertainty (a : Ledger) (ε b : ℝ) (r : Readouts) (same : Bool) : Fin 8 → ℝ :=
  ![ε, bar (a.target.diss 0) b, bar (a.target.diss 1) b,
    bar (a.target.diss 2) b, bar (a.target.diss 3) b,
    if same then 0 else a.target.width ε b + r.space,
    r.space + r.time, r.time]

structure Valid (x a : Ledger) (ε b : ℝ) (r : Readouts) (same : Bool) : Prop where
  source : HeatLoad.Enclosed x.target a.target ε b
  readings : Heat.ReadingBounds x.readouts a.readouts r
  exact_stop : r.stopped = 0
  coincident : same = true → x.readouts.space = x.target.total ∧ a.readouts.space = a.target.total

end Ledger

end Kasumi.Grid

namespace Kasumi.Grid
open General Validation
namespace Ledger.Valid
variable {x a : Ledger} {ε b : ℝ} {r : Readouts} {same : Bool} (hc : Valid x a ε b r same)
include hc

theorem stop : x.readouts.stopped = a.readouts.stopped := by
  have h := hc.readings.stopped
  rwa [hc.exact_stop, Heat.Gap, abs_nonpos_iff, sub_eq_zero] at h

theorem positive (k : Fin 8) (hk : General.physical k) : 0 ≤ x.values k := by
  fin_cases k
  · exact hc.source.signs.1
  · exact hc.source.signs.2 0
  · exact hc.source.signs.2 1
  · exact hc.source.signs.2 2
  · exact hc.source.signs.2 3
  all_goals simp +decide [General.physical] at hk

theorem space : Heat.Gap (x.values 5) (a.values 5) (a.uncertainty ε b r same 5) := by
  change Heat.Gap (x.readouts.space + -x.target.total) (a.readouts.space + -a.target.total)
    (if same then 0 else a.target.width ε b + r.space)
  split
  · next h =>
      obtain ⟨p,q⟩ := hc.coincident h
      simp [p,q,Heat.Gap]
  rw [add_comm (a.target.width ε b)]
  exact hc.readings.space.add hc.source.total.neg

theorem eight (k : Fin 8) :
    Heat.Gap (x.values k) (a.values k) (a.uncertainty ε b r same k) := by
  fin_cases k
  · exact hc.source.shock
  · exact hc.source.four.each 0
  · exact hc.source.four.each 1
  · exact hc.source.four.each 2
  · exact hc.source.four.each 3
  · exact hc.space
  · have e := hc.readings.time.sub hc.readings.space
    rw [add_comm r.time] at e
    exact e
  · have e := hc.readings.stopped.sub hc.readings.time
    rw [hc.exact_stop,zero_add] at e
    exact e

/-- Cancellation makes the total stopped error appreciably cheaper to
certify than adding the three individual error bars. -/
theorem stopped_error : |x.target.total - a.readouts.stopped| ≤
    |a.target.total - a.readouts.stopped| + a.target.width ε b := by
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add_right hc.source.total _)

theorem signed : x.values 5 + x.values 6 + x.values 7 =
    a.readouts.stopped - x.target.total := by
  rw [← hc.stop]
  change x.readouts.space + -x.target.total + (x.readouts.time - x.readouts.space) +
    (x.readouts.stopped - x.readouts.time) = _
  ring

end Ledger.Valid

end Kasumi.Grid

end

#print axioms Kasumi.Grid.HeatLoad.closed
#print axioms Kasumi.Grid.HeatLoad.Enclosed.shock
#print axioms Kasumi.Grid.HeatLoad.Enclosed.total
#print axioms Kasumi.Grid.HeatLoad.Enclosed.signs
#print axioms Kasumi.Grid.Ledger.sum
#print axioms Kasumi.Grid.Ledger.Valid.stop
#print axioms Kasumi.Grid.Ledger.Valid.positive
#print axioms Kasumi.Grid.Ledger.Valid.space
#print axioms Kasumi.Grid.Ledger.Valid.eight
#print axioms Kasumi.Grid.Ledger.Valid.stopped_error
#print axioms Kasumi.Grid.Ledger.Valid.signed
