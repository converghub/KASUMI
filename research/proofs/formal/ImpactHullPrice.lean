import ImpactHullWitness

/-! Two primal and two dual vectors compute the exact conditional minimax price of the product relaxation. Every admissible experiment lies inside it. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}

variable {F : Frame n} {b : Probe} {u v : QHeat} {w : Fin n → ℚ} {c R : ℝ}


structure Rate (n : ℕ) where
  left : QHeat
  right : QHeat
  debit : Fin n → ℚ
  credit : Fin n → ℚ

variable {s : Rate n}

def Priced (F : Frame n) (b : Probe) (s : Rate n) :=
  Checked F.p F.t b ∧
  Price.Match F.lo F.hi F.y F.r (-b.lower) s.left s.debit ∧
  Price.Match F.lo F.hi F.y F.r b.upper s.right s.credit

def low (F : Frame n) (s : Rate n) := -Cone.cap F.y F.r s.debit
def high (F : Frame n) (s : Rate n) := Cone.cap F.y F.r s.credit
def midpoint (F : Frame n) (s : Rate n) := (low F s + high F s)/2
def spread (F : Frame n) (s : Rate n) := (high F s - low F s)/2

def Safe (F : Frame n) (a : Atom) (c R : ℝ) :=
  ∀ x, Admissible x → Measured F x → |value F.t x a-c| ≤ R

def Robust (F : Frame n) (b : Probe) (c R : ℝ) :=
  Price.Protects (liftM ℝ F.lo) (liftM ℝ F.hi) (liftV ℝ F.y) (liftV ℝ F.r)
    (liftV ℝ strict) (liftV ℝ b.lower) (liftV ℝ b.upper) c R

theorem rational (h : Ready F) (hu : Feasible F u) (hs : Priced F b s) :
    Robust F b c R ↔ ↑(spread F s) + |c-↑(midpoint F s)| ≤ R := by
  unfold Robust
  rw [Price.rational_price h.ordered strict_nonnegative (outer_iff.mpr ⟨_,hu⟩)
    (ordered h.1 h.2.1 hs.1) hs.2.1 hs.2.2]
  simp only [spread,midpoint,low,high,Price.radius,Price.center,sub_neg_eq_add,
    sub_eq_add_neg,neg_neg,add_comm (-(Cone.cap F.y F.r s.debit))]

theorem guarantee (h : Ready F) (hb : Checked F.p F.t b) (hv : Robust F b c R) :
    Safe F b.atom c R := by
  intro x hx hy
  rw [←linear]
  exact hv _ (chart.mpr hx) (necessary h hx hy) _ (endpoint h.1 h.2.1 hb)

theorem price (h : Ready F) (hu : Feasible F u) (hs : Priced F b s) :
    Safe F b.atom (midpoint F s) (spread F s) :=
  guarantee h hs.1 ((rational h hu hs).mpr (by simp))

theorem interval (h : Ready F) (hu : Feasible F u) (hs : Priced F b s)
    (hx : Admissible x) (hy : Measured F x) :
    value F.t x b.atom ∈ Icc (low F s:ℝ) (high F s:ℝ) := by
  have he := abs_le.mp (price h hu hs x hx hy)
  unfold midpoint spread at he
  push_cast at he
  constructor <;> linarith

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.rational
#print axioms Kasumi.Impact.Port.Hull.guarantee
#print axioms Kasumi.Impact.Port.Hull.price
#print axioms Kasumi.Impact.Port.Hull.interval
