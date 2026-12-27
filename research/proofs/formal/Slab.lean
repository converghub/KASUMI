import MovingPatch
import Rectangle

/-! Integrate a pair of pieces on opposite sides of one graph.
The thermal jump flux on their common boundary is derived from
the conservative moving-face relations. -/
noncomputable section
namespace Kasumi.Slab
open MovingPatch MeasureTheory Set
open StiffPhase (EOS)
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]

structure Book where
  start : ℝ
  finish : ℝ
  outflow : ℝ
  reversible : ℝ
  shock : ℝ
  drag : ℝ

def Book.change (b : Book) := b.finish-b.start
def Book.net (b : Book) (du : ℝ) := du+b.outflow-b.reversible
def Book.closes (b : Book) :=
  b.net b.change = b.shock + b.drag ∧ 0 ≤ b.shock ∧ 0 ≤ b.drag

def Smooth (a b l r : ℝ) (F : ℝ → ℝ → ℝ) :=
  ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc l r)

def quad (a b l r : ℝ) (F : ℝ → ℝ → ℝ) :=
  ∫ t in a..b, ∫ x in l..r, F t x

structure Regular (g : I → EOS) (f : Frame A B) (w : Patch I A B) (a b l r : ℝ) : Prop where
  time : a ≤ b
  space : l ≤ r
  solves : ∀ t ∈ Icc a b, ∀ x ∈ Icc l r, Solves g f w t x
  storage : Smooth a b l r (store g w)
  flux : Smooth a b l r (current g f w)
  temporal : Smooth a b l r (differential g f w none)
  normal : Smooth a b l r (differential g f w (some none))
  pressure : Smooth a b l r (work g f w)
  heating : Smooth a b l r (drag w)
  side : Smooth a b l r (sideFlow g f w)

variable (g : I → EOS) (f : Frame A B) (w : Patch I A B) (a b l r : ℝ)

def energy (t : ℝ) := ∫ x in l..r, store g w t x
def face (x : ℝ) := ∫ t in a..b, current g f w t x

variable {g f w a b l r} {s : ℝ}

theorem split_integral (h : Regular g f w a b l r) :
    quad a b l r (fun t x => differential g f w none t x + differential g f w (some none) t x) =
      quad a b l r (work g f w) + quad a b l r (drag w) - quad a b l r (sideFlow g f w) := by
  rw [eq_sub_iff_add_eq,add_comm]
  have ct : Smooth a b l r
      (fun t x => differential g f w none t x + differential g f w (some none) t x) :=
    ContinuousOn.add h.temporal h.normal
  unfold quad
  rw [←Rectangle.add h.time h.space h.side ct,←Rectangle.add h.time h.space h.pressure h.heating]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.time]
  intro t ht
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.space]
  intro x hx
  exact (add_comm _ _).trans (eq_sub_iff_add_eq.mp (smooth (h.solves t ht x hx)))

theorem piece (h : Regular g f w a b l r) :
    energy g w l r b - energy g w l r a +
      (face g f w a b r - face g f w a b l) =
      quad a b l r (work g f w) + quad a b l r (drag w) - quad a b l r (sideFlow g f w) := by
  have z := Rectangle.gauss h.time h.space (store g w) (current g f w)
    (differential g f w none) (differential g f w (some none))
    (fun t ht x hx => storage (h.solves t ht x hx))
    (fun t ht x hx => normal_flux (h.solves t ht x hx))
    h.temporal h.normal h.storage h.flux
  rw [intervalIntegral.integral_sub (Rectangle.timeSlice h.time h.flux (right_mem_Icc.mpr h.space))
    (Rectangle.timeSlice h.time h.flux (left_mem_Icc.mpr h.space))] at z
  exact z.trans (split_integral h)

theorem positive (h : Regular g f w a b l r) : 0 ≤ quad a b l r (drag w) :=
  intervalIntegral.integral_nonneg h.time fun t ht => intervalIntegral.integral_nonneg
    h.space fun x hx => EulerRay.positive (h.solves t ht x hx).pde

structure Across (g : I → EOS) (f : Frame A B) (w z : Patch I A B)
    (a b l s r : ℝ) : Prop where
  left : Regular g f w a b l s
  right : Regular g f z a b s r
  front : ∀ t ∈ Icc a b, Interface g f w z t s
  rev : IntervalIntegrable (reversible g f w z s) volume a b
  heat : IntervalIntegrable (heating g f w z s) volume a b

def book (g : I → EOS) (f : Frame A B) (w z : Patch I A B) (a b l s r : ℝ) : Book :=
  ⟨energy g w l s a + energy g z s r a, energy g w l s b + energy g z s r b,
   face g f z a b r - face g f w a b l +
     quad a b l s (sideFlow g f w) + quad a b s r (sideFlow g f z),
   quad a b l s (work g f w) + quad a b s r (work g f z) + ∫ t in a..b, reversible g f w z s t,
   ∫ t in a..b, heating g f w z s t,
   quad a b l s (drag w) + quad a b s r (drag z)⟩

variable {z : Patch I A B}

theorem junction (h : Across g f w z a b l s r) :
    face g f z a b s - face g f w a b s =
      (∫ t in a..b, reversible g f w z s t) + ∫ t in a..b, heating g f w z s t := by
  rw [face,face,←intervalIntegral.integral_sub
    (Rectangle.timeSlice h.right.time h.right.flux (left_mem_Icc.mpr h.right.space))
    (Rectangle.timeSlice h.left.time h.left.flux (right_mem_Icc.mpr h.left.space)),
    ←intervalIntegral.integral_add h.rev h.heat]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.left.time]
  exact fun t ht => (jump (h.front t ht)).1

theorem balance (h : Across g f w z a b l s r) : (book g f w z a b l s r).closes := by
  refine ⟨?_,intervalIntegral.integral_nonneg h.left.time (fun t ht => (jump (h.front t ht)).2),
    add_nonneg (positive h.left) (positive h.right)⟩
  simp only [Book.net,Book.change,book]
  linarith only [piece h.left,piece h.right,junction h]

def collect {J : Type*} [Fintype J] (d : J → Book) : Book :=
  ⟨∑ j, (d j).start,∑ j, (d j).finish,∑ j, (d j).outflow,
   ∑ j, (d j).reversible,∑ j, (d j).shock,∑ j, (d j).drag⟩

theorem assemble {J : Type*} [Fintype J] {d : J → Book} (h : ∀ j, (d j).closes) :
    (collect d).closes := by
  refine ⟨?_,Finset.sum_nonneg fun j _ => (h j).2.1,Finset.sum_nonneg fun j _ => (h j).2.2⟩
  simp only [Book.net,Book.change,collect,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (h j).1
end Kasumi.Slab
#print axioms Kasumi.Slab.split_integral
#print axioms Kasumi.Slab.piece
#print axioms Kasumi.Slab.positive
#print axioms Kasumi.Slab.junction
#print axioms Kasumi.Slab.balance
#print axioms Kasumi.Slab.assemble
