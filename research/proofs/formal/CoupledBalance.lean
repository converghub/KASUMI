import CoupledSeams
import CoupledRecovery
import FiveTerms

/-! Integrate the differential system on a moving column. Arbitrarily
many seams may be fitted inside the column. Only the outside fluxes
survive. Join this result to the semi-discrete and two time histories. -/
noncomputable section
namespace Kasumi.Coupled.Balance
open Chart Seam MeasureTheory Finset

structure Ledger where
  first : ℝ
  last : ℝ
  exterior : ℝ
  work : ℝ
  front : ℝ
  drag : ℝ
  fluid : ℝ
  solid : ℝ
  slip : ℝ

def book (d : Ledger) : Slab.Book :=
  ⟨d.first,d.last,d.exterior,d.work,d.front,d.drag + d.fluid + d.solid + d.slip⟩

def Closed (d : Ledger) :=
  d.last - d.first + d.exterior - d.work =
    d.front + d.drag + d.fluid + d.solid + d.slip ∧
  0 ≤ d.front ∧ 0 ≤ d.drag ∧ 0 ≤ d.fluid ∧ 0 ≤ d.solid ∧ 0 ≤ d.slip

variable {I : Type*} [Fintype I] {n : ℕ}
structure Column (I : Type*) (n : ℕ) where
  B : Box
  T : Fin (n+1) → Tile I
  J : Fin n → Surface

structure Valid (c : Column I n) : Prop where
  bulk : ∀ i, Solution c.B (c.T i)
  seams : ∀ i, Sewn c.B (c.T i.castSucc) (c.T i.succ) (c.J i)

def start (c : Column I n) (i : Fin (n+1)) := flux c.B (field c.B (c.T i)) 0 c.B.a
def finish (c : Column I n) (i : Fin (n+1)) := flux c.B (field c.B (c.T i)) 0 c.B.b
def back (c : Column I n) (i : Fin (n+1)) :=
  flux c.B (field c.B (c.T i)) (dir c.B) c.B.a
def front (c : Column I n) (i : Fin (n+1)) :=
  flux c.B (field c.B (c.T i)) (dir c.B) c.B.b
def sides (c : Column I n) (i : Fin (n+1)) := wall c.B (field c.B (c.T i))
def integrate (c : Column I n) (f : Mixture I → Scalar) :=
  ∑ i, amount c.B (c.T i) (f (c.T i).m)
def surface (c : Column I n) (f : Surface → Vec → ℝ) :=
  ∑ i, area c.B (f (c.J i))

def ledger (c : Column I n) : Ledger :=
  ⟨∑ i, start c i,∑ i, finish c i,
    front c (Fin.last n) - back c 0 + ∑ i, sides c i,
    integrate c compression + surface c Surface.compression,surface c Surface.shock,
    integrate c drag,integrate c (fun m => loss m false),integrate c (fun m => loss m true),
    surface c Surface.slip⟩

variable {c : Column I n}

theorem telescope (h : Valid c) :
    (∑ i, front c i) - (∑ i, back c i) = front c (Fin.last n) - back c 0 -
      (surface c Surface.compression + surface c Surface.shock + surface c Surface.slip) := by
  have a : (∑ i : Fin n, (back c i.succ - front c i.castSucc)) =
      surface c Surface.compression + surface c Surface.shock + surface c Surface.slip := by
    unfold surface
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i _ => (seam_balance (h.seams i)).1
  rw [←a,Fin.sum_univ_castSucc (front c),Fin.sum_univ_succ (back c),sum_sub_distrib]
  ring

theorem five (h : Valid c) : Closed (ledger c) := by
  have a : (∑ i, (finish c i - start c i + (front c i - back c i) + sides c i)) =
      integrate c compression + integrate c drag + integrate c (fun m => loss m false) +
        integrate c (fun m => loss m true) := by
    unfold integrate
    simp only [←sum_add_distrib]
    exact sum_congr rfl fun i _ => (tile_balance (h.bulk i)).1
  simp only [sum_add_distrib,sum_sub_distrib,telescope h] at a
  refine ⟨?_,sum_nonneg (s := univ) (fun i _ => (seam_balance (h.seams i)).2.1),
    sum_nonneg (s := univ) (fun i _ => (tile_balance (h.bulk i)).2.1),
    sum_nonneg (s := univ) (fun i _ => (tile_balance (h.bulk i)).2.2.1),
    sum_nonneg (s := univ) (fun i _ => (tile_balance (h.bulk i)).2.2.2),
    sum_nonneg (s := univ) (fun i _ => (seam_balance (h.seams i)).2.2)⟩
  simp only [ledger]
  linarith only [a]

def sumLedger {K : Type*} [Fintype K] (d : K → Ledger) : Ledger :=
  ⟨∑ i, (d i).first,∑ i, (d i).last,∑ i, (d i).exterior,∑ i, (d i).work,
    ∑ i, (d i).front,∑ i, (d i).drag,∑ i, (d i).fluid,∑ i, (d i).solid,∑ i, (d i).slip⟩

theorem aggregate {K : Type*} [Fintype K] {d : K → Ledger} (h : ∀ i, Closed (d i)) :
    Closed (sumLedger d) := by
  refine ⟨?_,sum_nonneg (s := univ) (fun i _ => (h i).2.1),sum_nonneg (s := univ) (fun i _ => (h i).2.2.1),
    sum_nonneg (s := univ) (fun i _ => (h i).2.2.2.1),sum_nonneg (s := univ) (fun i _ => (h i).2.2.2.2.1),
    sum_nonneg (s := univ) (fun i _ => (h i).2.2.2.2.2)⟩
  simp only [sumLedger,←sum_add_distrib,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => (h i).1

theorem closes {d : Ledger} (h : Closed d) : (book d).closes := by
  rcases h with ⟨e,hf,hd,hv,hs,hj⟩
  refine ⟨?_,hf,add_nonneg (add_nonneg (add_nonneg hd hv) hs) hj⟩
  simp only [book, Slab.Book.net, Slab.Book.change]
  linarith only [e]

def heats (d : Ledger) : Fin 5 → ℝ := ![d.front,d.drag,d.fluid,d.solid,d.slip]

theorem heat_sum {d : Ledger} (h : Closed d) :
    (∑ i, heats d i) = (book d).net (book d).change ∧ ∀ i, 0 ≤ heats d i := by
  rcases h with ⟨e,hf,hd,hv,hs,hj⟩
  constructor
  · rw [Fin.sum_univ_five]
    exact e.symm
  · intro i
    fin_cases i
    · exact hf
    · exact hd
    · exact hv
    · exact hs
    · exact hj

open CompareFV FaceHeat Recovery
variable {C F P A : Type*} [Fintype C] [Fintype F] [Fintype P] [Fintype A]
  (S : Scheme C F P A) (q : ℝ → State C P A) (t : ℕ → ℝ)
  (v z : ℕ → State C P A) (N : ℕ) (a b : ℝ)

def allocation (d : Ledger) : Fin 8 → ℝ :=
  let e := FiveTerms.parts S q t v z N a b (book d)
  ![d.front,d.drag,d.fluid,d.solid,d.slip,e.space,e.time,e.iteration]

def reading (d : Ledger) := (book d).net (increment z N)

variable {S q t v z N a b} {g : P → StiffPhase.EOS}

theorem eight (hc : Valid c) (ht : c.B.a 0 = a) (hu : c.B.b 0 = b)
    (h : Trial g S q t v z N a b) :
    let d := ledger c
    let x := allocation S q t v z N a b d
    (∑ i, x i) = reading z N d ∧ (∀ i : Fin 5, 0 ≤ x (i.castLE (by decide))) ∧
    x 5 = internal (q b) - internal (q a) - (d.last - d.first) ∧
    x 6 = internal (v N) - internal (q b) ∧ x 7 = internal (z N) - internal (v N) ∧
    (x 7 = CompareFV.defect S t z N ↔ FiveTerms.drift S t v z N = 0) := by
  intro d x
  have time : a ≤ b := ht ▸ hu ▸ c.B.le 0
  have k := FiveTerms.compare (closes (five hc)) time h
  refine ⟨?_,?_,k.2.2.2⟩
  · rw [Fin.sum_univ_eight]
    unfold reading
    rw [k.1]
    simp [x,d,allocation,FiveTerms.Split.sum,FiveTerms.parts,book,add_assoc]
  · intro i
    have p := (heat_sum (five hc)).2 i
    fin_cases i <;> exact p

/-- Bound every component, including signed method differences. The
center is a function of observations. The actual allocation is used
only to prove coverage, never to compute the center. -/
theorem certified (hc : Valid c) (ht : c.B.a 0 = a) (hu : c.B.b 0 = b)
    (h : Trial g S q t v z N a b) (lo hi : Fin 8 → ℝ)
    (bounds : ∀ i, let x := allocation S q t v z N a b (ledger c) i
                   lo i ≤ x ∧ x ≤ hi i) :
    let B := reading z N (ledger c)
    let y := feasibleCenter lo hi B
    let r := prefixRadius lo hi B
    Feasible lo hi B y ∧ (∀ i, |y i - allocation S q t v z N a b (ledger c) i| ≤ r) ∧
    (∀ R, (∃ w, Feasible lo hi B w ∧ Covers lo hi B w R) ↔ r ≤ R) ∧
    ((∃! w, Feasible lo hi B w) ↔ lower lo hi B = upper lo hi B) := by
  intro B y r
  have hit : Feasible lo hi B (allocation S q t v z N a b (ledger c)) :=
    ⟨bounds,(eight hc ht hu h).1⟩
  have ok : ∃ x, Feasible lo hi B x := ⟨_,hit⟩
  have f := feasibleCenter_ok ok
  rw [prefix_exact ok] at f
  refine ⟨f.1,f.2 _ hit,fun R => ?_,unique_iff ok⟩
  rw [feasible_optimal ok,prefix_exact ok]

/-- A residual alone need not be the iteration error. Bound the drift
separately and keep the observed signed residual as the interval center. -/
def floors (ds dt dk δ : ℝ) : Fin 8 → ℝ :=
  ![0,0,0,0,0,-ds,-dt,δ-dk]
def ceilings (B ds dt dk δ : ℝ) : Fin 8 → ℝ :=
  let u := B + ds + dt + dk - δ
  ![u,u,u,u,u,ds,dt,δ+dk]

theorem coarse {x : Fin 8 → ℝ} {B ds dt dk δ : ℝ}
    (e : (∑ i, x i) = B) (p : ∀ i : Fin 5, 0 ≤ x (i.castLE (by decide)))
    (s : |x 5| ≤ ds) (u : |x 6| ≤ dt) (k : |x 7 - δ| ≤ dk) :
    Feasible (floors ds dt dk δ) (ceilings B ds dt dk δ) B x := by
  rw [Fin.sum_univ_eight] at e
  have hp : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ 0 ≤ x 4 :=
    ⟨p 0,p 1,p 2,p 3,p 4⟩
  have a := abs_le.mp s
  have b := abs_le.mp u
  have c := abs_le.mp k
  refine ⟨?_,by rw [Fin.sum_univ_eight,e]⟩
  intro i
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    revert i; decide
  rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0 ≤ x 0 ∧ x 0 ≤ B + ds + dt + dk - δ
    constructor <;> linarith only [e,hp,a,b,c]
  · change 0 ≤ x 1 ∧ x 1 ≤ B + ds + dt + dk - δ
    constructor <;> linarith only [e,hp,a,b,c]
  · change 0 ≤ x 2 ∧ x 2 ≤ B + ds + dt + dk - δ
    constructor <;> linarith only [e,hp,a,b,c]
  · change 0 ≤ x 3 ∧ x 3 ≤ B + ds + dt + dk - δ
    constructor <;> linarith only [e,hp,a,b,c]
  · change 0 ≤ x 4 ∧ x 4 ≤ B + ds + dt + dk - δ
    constructor <;> linarith only [e,hp,a,b,c]
  · exact a
  · exact b
  · change δ-dk ≤ x 7 ∧ x 7 ≤ δ+dk
    constructor <;> linarith only [c]

theorem posterior (hc : Valid c) (ht : c.B.a 0 = a) (hu : c.B.b 0 = b)
    (h : Trial g S q t v z N a b) {ds dt dk : ℝ}
    (hs : |internal (q b) - internal (q a) - ((ledger c).last - (ledger c).first)| ≤ ds)
    (hv : |internal (v N) - internal (q b)| ≤ dt)
    (hd : |FiveTerms.drift S t v z N| ≤ dk) :
    let B := reading z N (ledger c)
    let δ := CompareFV.defect S t z N
    let lo := floors ds dt dk δ
    let hi := ceilings B ds dt dk δ
    let x := allocation S q t v z N a b (ledger c)
    |increment z N - δ - ((ledger c).last - (ledger c).first)| ≤ ds + dt + dk ∧
    (∀ i, |feasibleCenter lo hi B i - x i| ≤ prefixRadius lo hi B) := by
  intro B δ lo hi x
  obtain ⟨e,p,r,w,l,_⟩ := eight hc ht hu h
  have u : |x 5| ≤ ds := by rw [show x 5 = _ from r]; exact hs
  have v' : |x 6| ≤ dt := by rw [show x 6 = _ from w]; exact hv
  have k : x 7 - δ = FiveTerms.drift S t v z N := add_sub_cancel_right _ _
  have k' : |x 7 - δ| ≤ dk := k.symm ▸ hd
  have hit : Feasible lo hi B x := coarse e p u v' k'
  refine ⟨?_,(certified hc ht hu h lo hi hit.1).2.1⟩
  have d : increment z N - δ - ((ledger c).last - (ledger c).first) =
      x 5 + x 6 + (x 7 - δ) := by
    change x 5 = _ at r
    change x 6 = _ at w
    change x 7 = _ at l
    rw [r,w,l,increment,h.initial.2]
    ring
  rw [d]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add u v')) k')

end Kasumi.Coupled.Balance
#print axioms Kasumi.Coupled.Balance.telescope
#print axioms Kasumi.Coupled.Balance.five
#print axioms Kasumi.Coupled.Balance.aggregate
#print axioms Kasumi.Coupled.Balance.closes
#print axioms Kasumi.Coupled.Balance.heat_sum
#print axioms Kasumi.Coupled.Balance.eight
#print axioms Kasumi.Coupled.Balance.certified
#print axioms Kasumi.Coupled.Balance.coarse
#print axioms Kasumi.Coupled.Balance.posterior
