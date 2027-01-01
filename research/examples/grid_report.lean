import grid_archive
import grid_readout

/-! The executable receipt, including every signed coordinate and outward radius, is a consequence of the mesh and history checks. -/
noncomputable section

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}
/-- Cache a step once for use in all four channels and all three costs. -/
def jobs {α : Type} (n : ℕ) (g : ℕ → α) :=
  Array.ofFn (fun i : Fin n => Task.spawn fun _ => g i)

def lookup {α : Type} (t : Array (Task α)) (g : ℕ → α) (i : ℕ) : α :=
  if h : i < t.size then t[i].get else g i

theorem lookup_eq {α : Type} (n : ℕ) (g : ℕ → α) : lookup (jobs n g) g = g := by
  funext i
  unfold lookup jobs
  split
  · rw [Array.getElem_ofFn]
    rfl
  · rfl

structure Summary where
  high : Evaluation
  low : Evaluation
  mid : Array ℤ
  work : ℤ
  sample : ℤ
  cost : ℚ

namespace Track
variable (t : Track m u K) (c : Settings)

def measure (i : ℕ) := m.evaluate (t.step i) c.degree c.amp c.bits
def pay (n : ℕ) := rangeSum n fun i => (t.measure c i).cost
def dose (n : ℕ) (k : Fin 4) := rangeSum n fun i => (t.measure c i).gram.getD k 0

theorem pay_eq (hc : m.check = true) (n : ℕ) :
    (t.pay c n:ℝ) = (t.program hc c).radius n := by
  simp [pay,rangeSum_eq,measure,Program.radius,Mesh.History.budget,program]

theorem dose_eq (hc : m.check = true) (hs : ∀ i < n, m.seriesCheck (t.step i) c.degree = true)
    (k : Fin 4) :
    (t.dose c n k:ℝ) =
      (t.program hc c).thermal (m.dense hc).mesh (m.dense hc).h c.degree n k := by
  rw [dose,rangeSum_eq,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (m.gram_eq (t.step i) c.degree c.amp c.bits hc (hs i (Finset.mem_range.mp hi)) k).symm

end Track

namespace Archive
variable (a : Archive m u K)

def stage (i : ℕ) : Summary :=
  let high := a.target.measure a.settings i
  let low := match a.alternative with
    | none => high
    | some t => t.measure a.settings i
  let y := m.run (a.input i)
  ⟨high,low,y.heat,y.work,m.beamStep a.selected.beam i,m.normUpper y.R0 a.settings.bits⟩

theorem stage_low (i : ℕ) : (a.stage i).low = a.selected.measure a.settings i := by
  simp only [stage,selected]
  cases a.alternative <;> rfl

def denominator (m : Model) : ℤ := 2*m.T^2*m.C*m.S*m.L*m.S

def summarize (n : ℕ) (f : ℕ → Summary) : Readout where
  targetShock := m.beamSweep a.target.beam n
  targetSlack := m.beamRounding a.target.beam n
  chosenShock := m.beamSweep a.selected.beam n
  chosenSlack := m.beamRounding a.selected.beam n
  sampled := ((total fun i : Fin n => (f i).sample : ℤ) : ℚ) / u.sampleDen
  targetHeat k := rangeSum n fun i => (f i).high.gram.getD k 0
  chosenHeat k := rangeSum n fun i => (f i).low.gram.getD k 0
  midHeat k := ((total fun i : Fin n => get (f i).mid k:ℤ):ℚ) / denominator m
  targetCost := rangeSum n fun i => (f i).high.cost
  chosenCost := rangeSum n fun i => (f i).low.cost
  cap := rangeSum n fun i => (f i).cost
  residual := ((total fun i : Fin n => (f i).work:ℤ):ℚ) / denominator m
  same := a.alternative.isNone

def receipt (n : ℕ) := a.summarize n (lookup (jobs n a.stage) a.stage)

theorem receipt_eq (n : ℕ) : a.receipt n = a.summarize n a.stage := by
  rw [receipt,lookup_eq]

theorem selected_dose (n : ℕ) :
    (a.receipt n).chosenHeat = a.selected.dose a.settings n := by
  rw [receipt_eq]
  funext k
  simp only [summarize,stage_low,Track.dose]

theorem selected_cost (n : ℕ) :
    (a.receipt n).chosenCost = a.selected.pay a.settings n := by
  rw [receipt_eq]
  simp only [summarize,stage_low,Track.pay]

end Archive

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}
namespace Archive
variable (a : Archive m u K) (hc : m.check = true)

theorem high_heat (h : a.Passed N) (hn : n ≤ N) (k : Fin 4) :
    ((a.receipt n).targetHeat k:ℝ) =
      (a.run hc).target.run.thermal (m.dense hc).mesh (m.dense hc).h a.settings.degree n k := by
  rw [receipt_eq]
  exact a.target.dose_eq a.settings hc (fun i hi =>
    (a.target.good h.high (hi.trans_le hn)).1) k

theorem low_heat (h : a.Passed N) (hn : n ≤ N) (k : Fin 4) :
    ((a.receipt n).chosenHeat k:ℝ) =
      (a.run hc).chosen.run.thermal (m.dense hc).mesh (m.dense hc).h a.settings.degree n k := by
  rw [selected_dose]
  exact a.selected.dose_eq a.settings hc (fun i hi =>
    (a.selected.good h.low (hi.trans_le hn)).1) k

theorem upper_cost (n : ℕ) :
    ((a.receipt n).targetCost:ℝ) = (a.run hc).target.run.radius n := by
  rw [receipt_eq]
  exact a.target.pay_eq a.settings hc n

theorem lower_cost (n : ℕ) :
    ((a.receipt n).chosenCost:ℝ) = (a.run hc).chosen.run.radius n := by
  rw [selected_cost]
  exact a.selected.pay_eq a.settings hc n

theorem cap_eq (n : ℕ) : (a.receipt n).cap = m.cap a.input n a.settings.bits := by
  rw [receipt_eq]
  simp only [summarize,rangeSum_eq]
  rfl

theorem heat_eq (h : a.Passed N) (hn : n ≤ N) (k : Fin 4) :
    ((a.receipt n).midHeat k:ℝ) = (a.run hc).trialHeat (m.dense hc).mesh n k := by
  change _ = Midpoint.H (m.dense hc).mesh (m.dense hc).h (m.nodes hc a.input) n k
  rw [(m.certify hc a.input h.chain).heat n hn k,receipt_eq]
  simp only [Model.amount,summarize,stage,total_eq,Rat.cast_div,Rat.cast_intCast]
  rw [Fin.sum_univ_eq_sum_range (fun i => get (m.run (a.input i)).heat k) n]
  rfl

theorem work_eq (h : a.Passed N) (hn : n ≤ N) :
    ((a.receipt n).residual:ℝ) =
      Midpoint.residualWork (m.dense hc).mesh (m.dense hc).h
        (a.run hc).chosen.run.mean (m.nodes hc a.input) n := by
  rw [a.mean hc,(m.certify hc a.input h.chain).work n hn,receipt_eq]
  simp only [Model.signedWork,summarize,stage,total_eq,Rat.cast_div,Rat.cast_intCast]
  rw [Fin.sum_univ_eq_sum_range (fun i => (m.run (a.input i)).work) n]
  rfl

end Archive

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}
namespace Archive
variable (a : Archive m u K) (hc : m.check = true)

theorem stopped (h : a.Passed N) (hn : n ≤ N) :
    ((a.receipt n).stopped:ℝ) = (a.run hc).stopped (m.dense hc).mesh n := by
  have hw := (a.run hc).signed_work (a.ready hc h) hn
  change (a.run hc).stopped (m.dense hc).mesh n -
    (a.selected.beam.sampled n + ∑ k, (a.run hc).trialHeat (m.dense hc).mesh n k) =
    -Midpoint.residualWork (m.dense hc).mesh (m.dense hc).h (a.run hc).chosen.run.mean
      (m.nodes hc a.input) n at hw
  have e : ((a.receipt n).sampled : ℝ) = a.selected.beam.sampled n := by
    rw [receipt_eq]
    exact m.beamSample_eq _ _
  simp only [Readout.stopped,Readout.time,Rat.cast_sub,Rat.cast_add,Readout.sum4_eq,
    a.heat_eq hc h hn,e,a.work_eq hc h hn]
  linarith only [hw]

theorem ledger (h : a.Passed N) (hn : n ≤ N) :
    (a.receipt n).ledger = (a.run hc).estimate (m.dense hc).mesh n := by
  have f : ((a.receipt n).targetShock : ℝ) = a.target.beam.sweep n := by
    rw [receipt_eq]
    exact m.beamSweep_eq _ _
  have g : ((a.receipt n).chosenShock : ℝ) = a.selected.beam.sweep n := by
    rw [receipt_eq]
    exact m.beamSweep_eq _ _
  have e : ((a.receipt n).sampled : ℝ) = a.selected.beam.sampled n := by
    rw [receipt_eq]
    exact m.beamSample_eq _ _
  simp only [Readout.ledger,a.stopped hc h hn,a.high_heat hc h hn,a.low_heat hc h hn,
      a.heat_eq hc h hn,f,g,e]
  rfl

theorem widths (h : a.Passed N) (hn : n ≤ N) :
    (a.receipt n).widths = (a.run hc).widths (m.dense hc).mesh n := by
  have e : ((a.receipt n).chosenSlack : ℝ) = a.selected.beam.rounding n := by
    rw [receipt_eq]
    exact m.beamRounding_eq _ _
  simp only [Readout.widths,e,a.low_heat hc h hn,a.heat_eq hc h hn,a.lower_cost hc,cap_eq]
  rfl

theorem valid (h : a.Passed N) {X Y : Path m.Col}
    (hcpl : (a.run hc).Certificate (m.dense hc).mesh N X Y) (hn : n ≤ N) :
    Ledger.Valid ((a.run hc).exactLedger (m.dense hc).mesh X Y n) (a.receipt n).ledger
      (a.receipt n).targetSlack (a.receipt n).targetCost (a.receipt n).widths (a.receipt n).same := by
  have e : ((a.receipt n).targetSlack : ℝ) = a.target.beam.rounding n := by
    rw [receipt_eq]
    exact m.beamRounding_eq _ _
  rw [a.ledger hc h hn,a.widths hc h hn,e,a.upper_cost hc,receipt_eq]
  exact hcpl.readings n hn

end Archive

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}
namespace Archive
variable (a : Archive m u K) (hc : m.check = true)

theorem nonnegative (h : a.Passed N) {X Y : Path m.Col}
    (hz : (a.run hc).Certificate (m.dense hc).mesh N X Y) (hn : n ≤ N) :
    (a.receipt n).good := by
  have cp := midpoint_losses ((a.run hc).step_pos hz.data).le hz.midpoint hn
  have cx := hz.physical.gram n hn
  have cy := hz.space.gram n hn
  refine ⟨(Rat.cast_nonneg (K:=ℝ)).mp ?_,(Rat.cast_nonneg (K:=ℝ)).mp ?_,
    (Rat.cast_nonneg (K:=ℝ)).mp ?_,fun k => (Rat.cast_nonneg (K:=ℝ)).mp ?_,
    fun k => (Rat.cast_nonneg (K:=ℝ)).mp ?_,fun k => (Rat.cast_nonneg (K:=ℝ)).mp ?_⟩
  · rw [a.upper_cost hc]
    exact cx.radius
  · rw [a.lower_cost hc]
    exact cy.radius
  · rw [cap_eq]
    exact cp.radius.trans (hz.data.upper _ hn)
  · rw [a.high_heat hc h hn]
    exact cx.nonneg k
  · rw [a.low_heat hc h hn]
    exact cy.nonneg k
  · rw [a.heat_eq hc h hn]
    exact cp.nonneg k

/-- Starting only with the two finite acceptance decisions, there is
one pair of unique time histories (on the steps actually computed),
one exact midpoint solution, and every prefix of the executable rational
receipt encloses the five physical amounts and all three signed errors. -/
theorem certify (hp : a.check N = true) :
    ∃ X Y, (a.run hc).Certificate (m.dense hc).mesh N X Y ∧
      ∀ n ≤ N, (a.receipt n).Certificate
        ((a.run hc).exactLedger (m.dense hc).mesh X Y n) a.settings.bits := by
  have h := a.passed hp
  obtain ⟨X,Y,hz⟩ := a.solution hc h
  exact ⟨X,Y,hz,fun n hn =>
    (a.receipt n).certify a.settings.bits (a.nonnegative hc h hz hn) (a.valid hc h hz hn)⟩

end Archive

end Kasumi.Grid.Integer.Sparse

end

#print axioms Kasumi.Grid.Integer.Sparse.lookup_eq
#print axioms Kasumi.Grid.Integer.Sparse.Track.pay_eq
#print axioms Kasumi.Grid.Integer.Sparse.Track.dose_eq
#print axioms Kasumi.Grid.Integer.Sparse.Archive.stage_low
#print axioms Kasumi.Grid.Integer.Sparse.Archive.receipt_eq
#print axioms Kasumi.Grid.Integer.Sparse.Archive.selected_dose
#print axioms Kasumi.Grid.Integer.Sparse.Archive.selected_cost
#print axioms Kasumi.Grid.Integer.Sparse.Archive.high_heat
#print axioms Kasumi.Grid.Integer.Sparse.Archive.low_heat
#print axioms Kasumi.Grid.Integer.Sparse.Archive.upper_cost
#print axioms Kasumi.Grid.Integer.Sparse.Archive.lower_cost
#print axioms Kasumi.Grid.Integer.Sparse.Archive.cap_eq
#print axioms Kasumi.Grid.Integer.Sparse.Archive.heat_eq
#print axioms Kasumi.Grid.Integer.Sparse.Archive.work_eq
#print axioms Kasumi.Grid.Integer.Sparse.Archive.stopped
#print axioms Kasumi.Grid.Integer.Sparse.Archive.ledger
#print axioms Kasumi.Grid.Integer.Sparse.Archive.widths
#print axioms Kasumi.Grid.Integer.Sparse.Archive.valid
#print axioms Kasumi.Grid.Integer.Sparse.Archive.nonnegative
#print axioms Kasumi.Grid.Integer.Sparse.Archive.certify
