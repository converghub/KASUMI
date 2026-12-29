import ImpactBoundaryEndpoint
import ImpactBoundaryWave
import ImpactRelaxFilm

/-! Closed real expressions for the nine entries of the caloric ledger.
Here u is the drift at the beginning of the observation window and U is
the specific caloric energy of the undisturbed plate at that instant. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Film

variable (d : Setup) {S : Stack} (w : Window S)

def deficit := fanMass S.water S.load * tailTime w ^ 2 / 2
def massTime := waterMass S * elapsed w - deficit w
def kinetic (S : Stack) (u : ℝ) := 2 * waterMass S * u ^ 2
def resistance (u : ℝ) := kinetic S u * (1 - Real.exp (-(2 * elapsed w)))
def viscous := 4 * massTime w * d.ν * d.α ^ 2
def slipHeat := 4 * massTime w * d.ν * d.α * d.V
def damping := 4 * steelMass w * riseTotal d w

def echoHeat (I : Incident) (L : Load) :=
  if I.delta L < 0 then 0 else shockHeat I.post (I.delta L)

def events :=
  -4 * w.start * shockHeat S.gas.a S.gas.d +
    4 * w.finish * echoHeat S.gas S.liquid.load +
    4 * S.arrive * shockHeat S.liquid S.water.d +
    4 * tailTime w * echoHeat S.water S.load

def scalarExterior (u : ℝ) :=
  -4 * elapsed w * S.gas.v * energyDensity S.gas.post + resistance w u +
    viscous d w + slipHeat d w

def scalarWork :=
  4 * (-w.start * S.gas.a.input S.gas.d +
    w.finish * thermalRate S.gas S.liquid.load +
    S.arrive * S.liquid.input S.water.d +
    tailTime w * (thermalRate S.water S.load + S.liquid.p * S.speed)) - events w

def scalarLedger (u U : ℝ) : Balance.Ledger where
  first := initialSlabs w U
  last := finalSlabs d w U
  exterior := scalarExterior d w u
  work := scalarWork w
  front := events w
  drag := resistance w u
  fluid := viscous d w
  solid := damping d w
  slip := slipHeat d w

theorem effective_drift (ht : d.start = w.start) : drift d w.start = d.W := by
  simp [drift,ht]

theorem kinetic_eq : (Relax.initial d w)^2 = kinetic S (drift d w.start) := by
  have he := Relax.scaled_kinetic d w w.start
  rw [Relax.initial_decay] at he
  exact he

theorem drag_eq : dragTotal d w = resistance w (drift d w.start) := by
  have he : Real.exp (w.start - w.finish) ^ 2 = Real.exp (-(2 * elapsed w)) := by
    rw [sq,←Real.exp_add,elapsed]
    congr 1
    ring
  rw [dragTotal,←Relax.restart d w.start w.finish,Relax.decay,mul_pow,he,resistance,kinetic]
  ring

theorem mass_time : Solution.exposure w = massTime w := by
  rw [Solution.exposure,massTime,deficit,fanMass,tailTime]
  split
  · rfl
  rw [zero_mul,zero_div,sub_zero]

theorem deficit_range :
    0 ≤ deficit w ∧ deficit w < waterMass S * elapsed w / 2 ∧
    (0 < deficit w ↔ S.water.delta S.load < 0) := by
  have he := Solution.exposure_bounds w
  rw [mass_time,massTime] at he
  refine ⟨by linarith only [he.2.1],by linarith only [he.1],?_⟩
  rw [←he.2.2,sub_lt_self_iff]

theorem viscous_eq : Solution.liquidTotal d w = viscous d w := by
  rw [Solution.liquidTotal,mass_time,viscous,fluidRate]
  ring

theorem slip_eq : Solution.slipTotal d w = slipHeat d w := by
  rw [Solution.slipTotal,mass_time,slipHeat,jointRate]
  ring

theorem damping_eq : solidTotal d w = damping d w := by
  rw [solidTotal,damping,riseTotal,solidRate]
  ring

theorem events_eq : 4 * w.events = events w := by
  rw [Window.events,shock_heat S.gas.a S.gas.strong.le,shock_heat S.liquid S.water.strong.le,
    echo_heat,echo_heat,events,echoHeat,echoHeat,tailTime]
  ring

theorem exterior_eq : exteriorTotal d w = scalarExterior d w (drift d w.start) := by
  rw [exteriorTotal,drag_eq,viscous_eq,slip_eq,scalarExterior]

theorem work_eq : workTotal w = scalarWork w := by
  rw [workTotal,events_eq,scalarWork,tailTime,S.solid_base]

theorem heats_eq (h : S.Oriented) (U : ℝ) :
    Solution.heating d w ones = Balance.heats (scalarLedger d w (drift d w.start) U) := by
  rw [Solution.totals d w h,Solution.entries d w h,events_eq,drag_eq,viscous_eq,damping_eq,slip_eq]
  rfl

theorem ledger_ext {x y : Balance.Ledger} (ha : x.first = y.first) (hb : x.last = y.last)
    (he : x.exterior = y.exterior) (hw : x.work = y.work)
    (hq : Balance.heats x = Balance.heats y) : x = y := by
  cases x
  cases y
  exact Balance.Ledger.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |>.mpr
    ⟨ha,hb,he,hw,congrFun hq 0,congrFun hq 1,congrFun hq 2,congrFun hq 3,congrFun hq 4⟩

theorem ledger_matches (h : S.Oriented) :
    Solution.ledger d w = scalarLedger d w (drift d w.start) (baseline d w) := by
  apply ledger_ext (initial_slabs d w) (final_slabs d w h)
  · exact (ledger_exterior d w h).trans (exterior_eq d w)
  · exact (ledger_work d w h).trans (work_eq w)
  rw [←Solution.totals d w h]
  exact heats_eq d w h _

theorem calibrated_ledger (h : S.Oriented) (ht : d.start = w.start) (he : S.solid.e = 1) :
    Solution.ledger d w = scalarLedger d w d.W 1 := by
  rw [ledger_matches d w h,effective_drift d w ht,calibrated d w ht he]

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.effective_drift
#print axioms Kasumi.Impact.Boundary.kinetic_eq
#print axioms Kasumi.Impact.Boundary.drag_eq
#print axioms Kasumi.Impact.Boundary.mass_time
#print axioms Kasumi.Impact.Boundary.deficit_range
#print axioms Kasumi.Impact.Boundary.viscous_eq
#print axioms Kasumi.Impact.Boundary.slip_eq
#print axioms Kasumi.Impact.Boundary.damping_eq
#print axioms Kasumi.Impact.Boundary.events_eq
#print axioms Kasumi.Impact.Boundary.exterior_eq
#print axioms Kasumi.Impact.Boundary.work_eq
#print axioms Kasumi.Impact.Boundary.heats_eq
#print axioms Kasumi.Impact.Boundary.ledger_ext
#print axioms Kasumi.Impact.Boundary.ledger_matches
#print axioms Kasumi.Impact.Boundary.calibrated_ledger
