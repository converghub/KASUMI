import GrainExchangeSharp
import GrainExchangeDynamics
import GrainExchangeFixed

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! A three-cell closed line with two interior x-faces. The other fourteen
faces are stationary. An oblate spheroid is centred at (7/4,0,0) in
cell-centre coordinates. Its x arms range from -1/32 to 1/32 and its
y and z arms fit in a single cell. -/

abbrev Three := Fin 3
abbrev BoxFace := (Fin 4) ⊕ (Three × Bool × Bool)

def lineDir : BoxFace → Axis
  | .inl _ => 0
  | .inr (_,b,_) => if b then 1 else 2

def lineSide (i : Three) (q : Slot) : BoxFace :=
  if q.1 = 0 then .inl (if q.2 then i.succ else i.castSucc)
  else .inr (i,decide (q.1=1),q.2)

def lineGrid : Pairing Three BoxFace where
  dir := lineDir
  sideFace := lineSide
  consistent := by
    rintro i ⟨d,b⟩
    fin_cases d <;> rfl
  used := by
    rintro (d | ⟨i,b,c⟩)
    · fin_cases d
      · exact ⟨0,(0,false),rfl⟩
      · exact ⟨0,(0,true),rfl⟩
      · exact ⟨1,(0,true),rfl⟩
      · exact ⟨2,(0,true),rfl⟩
    · cases b
      · exact ⟨i,(2,c),rfl⟩
      · exact ⟨i,(1,c),rfl⟩
  free := fun f => decide (f = .inl 1 ∨ f = .inl 2)

def shift (q : Point Unit) : ℝ :=
  if q.2.1 = 0 then (if q.2.2 then 1/32 else -(1/32)) else 0
def hot (q : Point Unit) := 1/4 - shift q
def lineWeight (i : Three) (q : Point Unit) : ℝ :=
  if i=0 then 0 else if i=1 then hot q else 1 - hot q

theorem hot_range (q : Point Unit) : 7/32 ≤ hot q ∧ hot q ≤ 9/32 := by
  unfold hot shift
  split_ifs <;> norm_num

theorem hot_values (q : Point Unit) : hot q = 7/32 ∨ hot q = 1/4 ∨ hot q = 9/32 := by
  unfold hot shift
  split_ifs <;> norm_num

def lineStencil : Stencil (Point Unit) Three where
  w := lineWeight
  nonneg := by
    intro i q
    have h := hot_range q
    unfold lineWeight
    split_ifs <;> linarith
  partition := by
    intro q
    simp +decide [Fin.sum_univ_succ,lineWeight]

def bead : Grain where
  M := 3/4
  a := (3/8)/Real.sqrt (3/5)
  c := (1/32)/Real.sqrt (3/5)
  n := unit 0
  mass := by norm_num
  equator := by positivity
  pole := by positivity
  normal := by rw [dot_axis]; rfl

def lineCase : Exchange Unit Three BoxFace where
  body := fun _ => bead
  cell := fun i => if i=2 then 9/16 else 3/16
  grid := mac lineGrid
  map := lineStencil
  pos := by intro i; split <;> norm_num

def pulse (L : ℝ) (f : BoxFace) := if f = .inl 1 then (96:ℝ)/L else 0
def ticks : Packets Three (Point Unit) := fun i _ k => if i=2 ∧ k=0 then 1 else 0

theorem pulse_closed (L : ℝ) : Closed lineCase.grid (pulse L) := by
  intro f hf
  by_cases h : f = .inl 1
  · subst f
    contradiction
  · simp only [pulse,if_neg h]

theorem pulse_cells (L : ℝ) (i : Three) :
    cellVelocity lineCase.grid (pulse L) i =
      if i=2 then 0 else (48/L : ℝ) • unit 0 := by
  funext d
  rw [show lineCase.grid = mac lineGrid from rfl,mac_average]
  fin_cases i <;> fin_cases d <;> simp +decide [pulse,lineGrid,lineSide,unit] <;> ring

theorem bead_mass (q : Point Unit) : nodeMass lineCase.body q = 1/8 := by
  change (3/4:ℝ)/6 = 1/8
  norm_num

theorem bead_weight (i : Three) (q : Point Unit) :
    weights lineCase.map (nodeMass lineCase.body) i q = lineWeight i q * (1/8) := by
  rw [weights,bead_mass]
  rfl

theorem line_load (i : Three) :
    load lineCase.map (nodeMass lineCase.body) i =
      if i=0 then 0 else if i=1 then 3/16 else 9/16 := by
  simp only [load,bead_weight,Fintype.sum_prod_type,Fintype.sum_unique,Fintype.sum_bool]
  fin_cases i <;> simp +decide [Fin.sum_univ_succ,lineWeight,hot,shift] <;> norm_num

theorem line_factor (q : Point Unit) : factor lineCase q = 2 := by
  simp only [factor,diagonal,crowd,line_load]
  simp +decide [lineCase,lineStencil,lineWeight,Fin.sum_univ_succ]
  ring

theorem line_slip (L : ℝ) (q : Point Unit) :
    misfit lineCase (pulse L) 0 q = (48*hot q/L : ℝ) • unit 0 := by
  rw [misfit]
  change _ - rigid _ (translation 0) _ = _
  rw [rigid_translation,sub_zero]
  simp only [gather,pulse_cells]
  simp +decide [lineCase,lineStencil,lineWeight,Fin.sum_univ_succ,smul_smul]
  congr 1
  ring

theorem line_trial (L : ℝ) (q : Point Unit) :
    trial lineCase (pulse L) 0 (factor lineCase) 1 q = (3*hot q/L : ℝ) • unit 0 := by
  rw [trial,scaled,bead_mass,line_factor,line_slip,smul_smul]
  congr 1
  ring

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.hot_range
#print axioms Kasumi.GrainExchange.hot_values
#print axioms Kasumi.GrainExchange.pulse_closed
#print axioms Kasumi.GrainExchange.pulse_cells
#print axioms Kasumi.GrainExchange.bead_mass
#print axioms Kasumi.GrainExchange.bead_weight
#print axioms Kasumi.GrainExchange.line_load
#print axioms Kasumi.GrainExchange.line_factor
#print axioms Kasumi.GrainExchange.line_slip
#print axioms Kasumi.GrainExchange.line_trial
