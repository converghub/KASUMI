import ImpactInstrument

/-! Indistinguishable dissipating experiments. Every member satisfies
the five-positive ledger, for every liquid reflection regime. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled

variable {a a' : Fluid} {o : Shot} {B : Bench o} (d : Setup) (E : Study B)
  (h : Fits o a) (k : Fits o a')

theorem fixed_flow (B : Bench o) (h : Fits o a) (k : Fits o a') :
    returnFlow (B.data h) = returnFlow (B.data k) := by
  simp only [returnFlow,reverseLine,aligned,B.transmission,B.time,B.speed]
  rfl

theorem fixed_solid :
    moving (E.run h) = moving (E.run k) := by
  simp only [moving,aligned,B.time,B.speed]
  rfl

theorem fixed_before (b i : Bool) :
    erase (sheet d b i (waiting (E.run h))) = erase (sheet d b i (waiting (E.run k))) := by
  have hs : (B.data h).gas.s = (B.data k).gas.s := h.s.trans k.s.symm
  simp only [waiting,initialGas,sheet,erase,hs,B.air h k,B.seen h k]
  rfl

theorem fixed_cross (b i : Bool) :
    erase (sheet d b i (crossing (E.run h))) = erase (sheet d b i (crossing (E.run k))) := by
  simp only [crossing,sheet,travel,E.gas,erase,B.seen h k,B.transmission]
  rfl

theorem fixed_after (b i : Bool) :
    erase (sheet d b i (coupled (E.run h))) = erase (sheet d b i (coupled (E.run k))) := by
  simp only [coupled,sheet,E.gas,erase,B.seen h k,fixed_flow B h k,fixed_solid E h k]

theorem fixed_release (b i : Bool) :
    erase (Release.after d (E.run h) b i) = erase (Release.after d (E.run k) b i) := by
  simp only [Release.after,Release.upstream,Release.downstream,Release.cell,Release.forward,
    reverseLine,aligned,fixed_solid E h k,B.time,B.speed,B.transmission,
    sheet,E.gas,erase,B.seen h k]
  rfl

theorem fixed_terminal (b i : Bool) :
    erase (terminalRow d (E.run h) b i) = erase (terminalRow d (E.run k) b i) := by
  have eqn : (B.data h).water.delta (B.data h).load = (B.data k).water.delta (B.data k).load :=
    by rw [B.transmission,B.transmission]; rfl
  rw [terminalRow,terminalRow,eqn]
  split
  · exact fixed_release d E h k b i
  exact fixed_after d E h k b i

theorem same_capture : record d (E.run h) = record d (E.run k) := by
  unfold record
  rw [B.time,B.time]
  congr 1
  · exact funext fun b => funext (fixed_before d E h k b)
  · exact funext fun b => funext (fixed_cross d E h k b)
  exact funext fun b => funext (fixed_terminal d E h k b)

theorem same_balance :
    (Solution.ledger d (E.run h)).first = (Solution.ledger d (E.run k)).first ∧
    (Solution.ledger d (E.run h)).last = (Solution.ledger d (E.run k)).last ∧
    (Solution.ledger d (E.run h)).exterior = (Solution.ledger d (E.run k)).exterior := by
  rw [←initial_eq,←initial_eq,←terminal_eq,←terminal_eq,←exposed_eq,←exposed_eq,
    same_capture d E h k]
  exact ⟨rfl,rfl,rfl⟩

theorem shock_identity (ha : Fits o a) :
    (Solution.ledger d (E.run ha)).front = 4*(E.run ha).events :=
  congrFun (Solution.entries d (E.run ha) (E.valid ha)) 0

theorem same_exposure : Solution.exposure (E.run h) = Solution.exposure (E.run k) := by
  simp only [Solution.exposure,Release.exposure,Release.deficit,Release.uptake,
    B.transmission,B.time]
  rfl

theorem read_four {m n : Balance.Ledger} {a b g f s j : ℝ}
    (u : Balance.heats m = ![a,g,f,s,j]) (v : Balance.heats n = ![b,g,f,s,j]) :
    m.drag = n.drag ∧ m.fluid = n.fluid ∧ m.solid = n.solid ∧ m.slip = n.slip :=
  ⟨(congrFun u 1).trans (congrFun v 1).symm,(congrFun u 2).trans (congrFun v 2).symm,
    (congrFun u 3).trans (congrFun v 3).symm,(congrFun u 4).trans (congrFun v 4).symm⟩

theorem same_four :
    let m := Solution.ledger d (E.run h)
    let n := Solution.ledger d (E.run k)
    m.drag = n.drag ∧ m.fluid = n.fluid ∧ m.solid = n.solid ∧ m.slip = n.slip := by
  have x := Solution.entries d (E.run h) (E.valid h)
  have y := Solution.entries d (E.run k) (E.valid k)
  unfold Solution.liquidTotal Solution.slipTotal at x y
  rw [same_exposure E h k] at x
  exact read_four x y

theorem ambiguity :
    let m := Solution.ledger d (E.run h)
    let n := Solution.ledger d (E.run k)
    m.front - n.front = (4 * (-E.start)) * (a.heat o.d - a'.heat o.d) ∧
    m.front - n.front = n.work - m.work ∧ (m.front = n.front ↔ a = a') := by
  intro m n
  have j : m.front = 4*(E.run h).events := shock_identity d E h
  have r : n.front = 4*(E.run k).events := shock_identity d E k
  refine ⟨?_,?_,?_⟩
  · rw [j,r,E.events,E.events]
    ring
  · obtain ⟨f,l,x⟩ := same_balance d E h k
    obtain ⟨q,t,u,v⟩ := same_four d E h k
    have a₁ := (Solution.five d (E.run h) (E.valid h)).1
    have a₂ := (Solution.five d (E.run k) (E.valid k)).1
    unfold m n
    rw [f,l,x,q,t,u,v] at a₁
    linear_combination a₂ - a₁
  rw [j,r,mul_right_inj' (by norm_num : (4:ℝ) ≠ 0),E.heat_injective h k]

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.fixed_flow
#print axioms Kasumi.Impact.Film.fixed_solid
#print axioms Kasumi.Impact.Film.fixed_before
#print axioms Kasumi.Impact.Film.fixed_cross
#print axioms Kasumi.Impact.Film.fixed_after
#print axioms Kasumi.Impact.Film.fixed_release
#print axioms Kasumi.Impact.Film.fixed_terminal
#print axioms Kasumi.Impact.Film.same_capture
#print axioms Kasumi.Impact.Film.same_balance
#print axioms Kasumi.Impact.Film.shock_identity
#print axioms Kasumi.Impact.Film.same_exposure
#print axioms Kasumi.Impact.Film.read_four
#print axioms Kasumi.Impact.Film.same_four
#print axioms Kasumi.Impact.Film.ambiguity
