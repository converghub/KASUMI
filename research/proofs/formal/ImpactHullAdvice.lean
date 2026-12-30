import ImpactHullDelivery

/-! The unconstrained time-error decoder pays at least four error units on a raw three-dimensional observation cube, whatever the reported centre. The far corners need not be realizable. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}

variable {F : Frame n} {b : Probe} {u v : QHeat} {w : Fin n → ℚ} {c R : ℝ}


def direction (δ : ℝ) : Triple := ![δ,δ,-δ]

theorem shift {h : ℝ} {n j : ℕ} (hh : 0 < h) (hn : 0 < n) (hj : 0 < j)
    (y : Triple) (δ : ℝ) :
    infer h n j (y+direction δ) 1 = infer h n j y 1 + 4*δ := by
  rw [by_rows hh hn hj,by_rows hh hn hj]
  simp [Port.value,rows,direction,Fin.sum_univ_three]
  ring

def Cube (h : ℝ) (n j : ℕ) (y : Triple) (δ c R : ℝ) :=
  ∀ z : Triple, (∀ i, |z i-y i| ≤ δ) → |infer h n j z 1-c| ≤ R

theorem raw_lower {h δ : ℝ} {n j : ℕ} {y : Triple}
    (hh : 0 < h) (hn : 0 < n) (hj : 0 < j) (hδ : 0 ≤ δ) (hc : Cube h n j y δ c R) :
    4*δ + |infer h n j y 1-c| ≤ R := by
  have hr := hc (y+direction δ) (by
    intro i
    fin_cases i <;> simp [direction,abs_of_nonneg hδ])
  have hl := hc (y+direction (-δ)) (by
    intro i
    fin_cases i <;> simp [direction,abs_of_nonneg hδ])
  rw [shift hh hn hj,abs_le] at hr hl
  rw [←le_sub_iff_add_le',abs_le]
  constructor <;> linarith only [hr,hl]

theorem raw_cost {h δ : ℝ} {n j : ℕ}
    (hh : 0 < h) (hn : 0 < n) (hj : 0 < j) (hδ : 0 ≤ δ) (y : Triple) :
    4*δ ≤ Port.cost (rows h n j 1) (fun _ => δ) := by
  have hx : Cube h n j y δ (infer h n j y 1) (Port.cost (rows h n j 1) (fun _ => δ)) :=
    fun z hz => Port.radius hh hn hj (d:=fun _ => δ) hz 1
  simpa using raw_lower hh hn hj hδ hx

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.shift
#print axioms Kasumi.Impact.Port.Hull.raw_lower
#print axioms Kasumi.Impact.Port.Hull.raw_cost
