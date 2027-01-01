import grid_ledger
import grid_incident

/-! One coupled certificate. The ray data select both the pressure knots and the shock dosage. The row transpose, state history, discrete work and eight readings use the same mesh. -/
noncomputable section

namespace Kasumi.Grid
open Mesh Mesh.History Incident
variable {I R J : Type} [Fintype I] [Fintype R] [Fintype J] {u : Units}
  {g : Mesh I R} {m N n : ℕ} {p : State I} {h : ℝ}
/-- Each gas cell contributes four pressure traces and refers to one
volumetric strain row in the same mesh used to compute the losses. -/
structure Beam (R J : Type) (u : Units) where
  row : J → R
  ray : J → Fin 4 → Column u

namespace Beam
variable (a : Beam R J u)

def lines (j : J × Fin 4) := a.ray j.1 j.2

def force (g : Mesh I R) (n : ℕ) : Field I :=
  fun i => u.n * (∑ j, g.coeff (a.row j) i * (Quadrature.pressure (a.ray j) n:ℝ)) /
    ((u.V:ℝ)*u.n^3)

def incident (n : ℕ) := (Series.bundle a.lines).trueHeat (u.time n)
def sweep (n : ℕ) := (Series.lowerNum a.lines n:ℝ) / u.denominator
def rounding (n : ℕ) := (Series.slackNum a.lines n:ℝ) / u.denominator
def sampled (n : ℕ) := (Series.midpointNum a.lines n:ℝ) / u.sampleDen

omit [Fintype R] [Fintype J] in
theorem pressure (j : J) (n : ℕ) :
    0 ≤ Quadrature.pressure (a.ray j) n ∧
    (Quadrature.pressure (a.ray j) n : ℝ) / u.V ≤ Quadrature.exact (a.ray j) n ∧
    Quadrature.exact (a.ray j) n < (Quadrature.pressure (a.ray j) n : ℝ) / u.V + 1 / u.V :=
  Quadrature.enclosure _ _

omit [Fintype R] in
theorem enclosure (n : ℕ) :
    0 ≤ a.sweep n ∧ a.sweep n ≤ a.incident n ∧
      a.incident n ≤ a.sweep n + a.rounding n := by
  simpa only [Int.cast_add,add_div] using Series.enclose a.lines (Int.natCast_nonneg n)

end Beam

/-- Each experiment uses one load projection throughout. Even when its polynomial
is poor, its residuals are evaluated against these prescribed knots. -/
structure Experiment (I R J : Type) (u : Units) where
  beam : Beam R J u
  run : Program I

namespace Experiment
variable (a : Experiment I R J u)

structure Checked (g : Mesh I R) (h : ℝ) (m N : ℕ) (p : State I) : Prop where
  fits : a.run.Fits g h m N p
  left : ∀ i < N, a.run.left i = a.beam.force g i
  right : ∀ i < N, a.run.right i = a.beam.force g (i+1)

def reported (g : Mesh I R) (h : ℝ) (m n : ℕ) : HeatLoad :=
  ⟨a.beam.sweep n, a.run.thermal g h m n⟩

def actual (g : Mesh I R) (h : ℝ) (X : Path I) (n : ℕ) : HeatLoad :=
  ⟨a.beam.incident n,fun k => amount g n h k X⟩

def width (g : Mesh I R) (h : ℝ) (m n : ℕ) :=
  (a.reported g h m n).width (a.beam.rounding n) (a.run.radius n)

theorem enclose {X : Path I} (hx : a.run.Certified g h m N p X) (hn : n ≤ N) :
    HeatLoad.Enclosed (a.actual g h X n) (a.reported g h m n)
      (a.beam.rounding n) (a.run.radius n) := by
  obtain ⟨c,d,e⟩ := a.beam.enclosure n
  exact ⟨c,d,e,hx.gram n hn⟩

end Experiment

end Kasumi.Grid

namespace Kasumi.Grid
open Mesh Mesh.History Incident
variable {I R J : Type} [Fintype I] [Fintype R] [Fintype J] {u : Units}
  {g : Mesh I R} {m N n : ℕ} {p : State I} {h : ℝ}
open General Validation

/-- The archive supplies one sequence of midpoint states and two
reconstructions. They have a common mesh, time partition and initial datum. -/
structure Run (I R J : Type) (u : Units) where
  target : Experiment I R J u
  chosen : Experiment I R J u
  step : ℝ
  order : ℕ
  states : ℕ → State I
  cap : ℕ → ℝ
  same : Bool

namespace Run
variable (z : Run I R J u)

structure Ready (g : Mesh I R) (N : ℕ) : Prop where
  time : z.step = 1 / (u.T:ℝ)
  order : 1 ≤ z.order
  main : z.target.Checked g z.step z.order N (z.states 0)
  spatial : z.chosen.Checked g z.step z.order N (z.states 0)
  identity : z.same = true → z.chosen = z.target
  motion : ∀ n < N, Kinematic z.step (z.states n) (z.states (n+1))
  upper : ∀ n ≤ N, Midpoint.budget g z.step z.chosen.run.mean z.states n ≤ z.cap n

def limit (g : Mesh I R) := Midpoint.solve g z.step z.chosen.run.mean (z.states 0)

def trialHeat (g : Mesh I R) := Midpoint.H g z.step z.states

def solverWidth (g : Mesh I R) (n : ℕ) := bar (∑ k, z.trialHeat g n k) (z.cap n)

/-- The public stopped readout uses external work and the net mechanical
energy change. It is independently measurable without summing row losses. -/
def stopped (g : Mesh I R) (n : ℕ) :=
  z.chosen.beam.sampled n + Midpoint.work z.step z.chosen.run.mean z.states n +
    (g.square (z.states 0) - g.square (z.states n))/2

def estimate (g : Mesh I R) (n : ℕ) : Ledger :=
  ⟨z.target.reported g z.step z.order n,
    ⟨(z.chosen.reported g z.step z.order n).total,
      z.chosen.beam.sampled n + ∑ k, z.trialHeat g n k,
      z.stopped g n⟩⟩

def exactLedger (g : Mesh I R) (X Y : Path I) (n : ℕ) : Ledger :=
  ⟨z.target.actual g z.step X n,
    ⟨(z.chosen.actual g z.step Y n).total,
      z.chosen.beam.sampled n + ∑ k, Midpoint.H g z.step (z.limit g) n k,
      z.stopped g n⟩⟩

def widths (g : Mesh I R) (n : ℕ) : Readouts :=
  ⟨z.chosen.width g z.step z.order n,z.solverWidth g n,0⟩

def bars (g : Mesh I R) (n : ℕ) :=
  (z.estimate g n).uncertainty (z.target.beam.rounding n) (z.target.run.radius n)
    (z.widths g n) z.same

def netError (g : Mesh I R) (n : ℕ) :=
  |(z.estimate g n).target.total - z.stopped g n| + z.target.width g z.step z.order n

theorem step_pos (hc : z.Ready g N) : 0 < z.step := by
  rw [hc.time]
  exact one_div_pos.mpr u.tpos

theorem signed_work (hc : z.Ready g N) (hn : n ≤ N) :
    (z.estimate g n).values 7 =
      -Midpoint.residualWork g z.step z.chosen.run.mean z.states n := by
  have hw := (Midpoint.certify g (z.step_pos hc).le z.chosen.run.mean z.states N
    hc.motion).reported n hn
  change z.stopped g n - (z.chosen.beam.sampled n + ∑ k, z.trialHeat g n k) = _
  unfold stopped trialHeat
  linarith only [hw]

end Run

end Kasumi.Grid

namespace Kasumi.Grid
open Mesh Mesh.History Incident
variable {I R J : Type} [Fintype I] [Fintype R] [Fintype J] {u : Units}
  {g : Mesh I R} {m N n : ℕ} {p : State I} {h : ℝ}
open General Validation
namespace Run
variable (z : Run I R J u)

theorem readings (hc : z.Ready g N) {X Y : Path I}
    (hx : z.target.run.Certified g z.step z.order N (z.states 0) X)
    (hy : z.chosen.run.Certified g z.step z.order N (z.states 0) Y)
    (he : z.same = true → Y = X)
    (hn : n ≤ N) :
    Ledger.Valid (z.exactLedger g X Y n) (z.estimate g n)
      (z.target.beam.rounding n) (z.target.run.radius n) (z.widths g n) z.same := by
  have hm := Midpoint.certify g (z.step_pos hc).le z.chosen.run.mean z.states N hc.motion
  have hq := (midpoint_losses (z.step_pos hc).le hm hn).scale (hc.upper n hn)
  refine ⟨z.target.enclose hx hn,⟨(z.chosen.enclose hy hn).total,?_,Heat.exact_value _⟩,rfl,?_⟩
  · have h1 : Heat.Gap _ _ _ := hq.total
    have h2 := (Heat.exact_value (z.chosen.beam.sampled n)).add h1
    rw [zero_add] at h2
    exact h2
  · intro hs
    dsimp only [exactLedger,estimate]
    rw [hc.identity hs,he hs]
    exact ⟨rfl,rfl⟩

structure Certificate (g : Mesh I R) (N : ℕ) (X Y : Path I) : Prop where
  data : z.Ready g N
  physical : z.target.run.Certified g z.step z.order N (z.states 0) X
  space : z.chosen.run.Certified g z.step z.order N (z.states 0) Y
  midpoint : Midpoint.Certificate g z.step z.chosen.run.mean z.states N
  energy : ∀ n ≤ N, let a := (z.target.actual g z.step X n)
    g.square (X n 0)/2 + a.total =
      g.square (z.states 0)/2 + supplied n z.step (z.target.run.applied z.step) X + a.shock
  trial : ∀ n ≤ N, (z.estimate g n).values 7 =
    -Midpoint.residualWork g z.step z.chosen.run.mean z.states n
  readings : ∀ n ≤ N, Ledger.Valid (z.exactLedger g X Y n) (z.estimate g n)
      (z.target.beam.rounding n) (z.target.run.radius n) (z.widths g n) z.same
  intervals : ∀ n ≤ N, ∀ k,
    |(z.exactLedger g X Y n).values k - (z.estimate g n).values k| ≤ z.bars g n k
  sum : ∀ n ≤ N, (∑ k, (z.exactLedger g X Y n).values k) =
    z.stopped g n ∧ (∑ k, (z.estimate g n).values k) = z.stopped g n
  total : ∀ n ≤ N, |(z.exactLedger g X Y n).target.total - (z.estimate g n).target.total| ≤
    z.target.width g z.step z.order n
  error : ∀ n ≤ N, |(z.exactLedger g X Y n).target.total - z.stopped g n| ≤ z.netError g n

/-- The same two paths and the same implicit solve certify every prefix.
Neither a comparison trajectory nor an error estimate from a mesh pair
is an input. -/
theorem integrated (hc : z.Ready g N) : ∃ X Y, z.Certificate g N X Y := by
  have hp := z.step_pos hc
  obtain ⟨X,hx⟩ := z.target.run.verify hp hc.order hc.main.fits
  have hcand : ∃ Y, z.chosen.run.Certified g z.step z.order N (z.states 0) Y ∧
      (z.same = true → Y = X) := by
    by_cases hs : z.same = true
    · exact ⟨X,by rw [hc.identity hs]; exact hx, fun _ => rfl⟩
    obtain ⟨Y,hy⟩ := z.chosen.run.verify hp hc.order hc.spatial.fits
    exact ⟨Y,hy,fun hh => (hs hh).elim⟩
  obtain ⟨Y,hy,he⟩ := hcand
  have every (n : ℕ) (hn : n ≤ N) := z.readings hc hx hy he hn
  refine ⟨X,Y,hc,hx,hy,Midpoint.certify g hp.le _ _ _ hc.motion,?_,
    fun _ hn => z.signed_work hc hn,every,fun n hn => (every n hn).eight,
    fun _ _ => ⟨Ledger.sum _,Ledger.sum _⟩,
    fun n hn => (every n hn).source.total,fun n hn => (every n hn).stopped_error⟩
  intro n hn
  dsimp only [Experiment.actual,HeatLoad.total]
  have h := hx.solution.balance n hn
  linarith only [h]

end Run

end Kasumi.Grid

end

#print axioms Kasumi.Grid.Beam.pressure
#print axioms Kasumi.Grid.Beam.enclosure
#print axioms Kasumi.Grid.Experiment.enclose
#print axioms Kasumi.Grid.Run.step_pos
#print axioms Kasumi.Grid.Run.signed_work
#print axioms Kasumi.Grid.Run.readings
#print axioms Kasumi.Grid.Run.integrated
