import ImpactHullCheck

/-! Transfer from the exact conditional centre and radius to saved decimal and binary readings. A rational bracket can hold both representations of the printed centre. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}

variable {F : Frame n} {b : Probe} {u v : QHeat} {w : Fin n → ℚ} {c R : ℝ}


structure Saved where
  center : Box
  allowance : ℚ

def Rounds (l r : ℚ) (v : Saved) :=
  v.center.lo ≤ v.center.hi ∧ v.center.hi-l ≤ v.allowance ∧ r-v.center.lo ≤ v.allowance

instance (l r : ℚ) (v : Saved) : Decidable (Rounds l r v) := by
  unfold Rounds
  infer_instance

def Covered (F : Frame n) (a : Atom) (v : Saved) :=
  ∀ m c, Holds v.center c → Physical F m a c (v.allowance:ℝ)

theorem rounded {z : Saved} {l r : ℚ} (hr : Rounds l r z)
    (hh : ∀ m, Physical F m a (((l+r)/2:ℚ):ℝ) (((r-l)/2:ℚ):ℝ)) : Covered F a z := by
  intro m c hc x k g ht ho
  have hv := abs_le.mp (hh m x k g ht ho)
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hr.2.1
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr.2.2
  push_cast at hv h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hv,hc.1,hc.2]

def Certified (F : Frame n) (a : Atom) (l r q : ℚ) (z : Saved) :=
  (∀ m, Physical F m a (((l+r)/2:ℚ):ℝ) (((r-l)/2:ℚ):ℝ)) ∧
  Covered F a z ∧
  (∀ m, Allowed m → Found F m ∧ ∀ c R, Physical F m a c R → ↑q ≤ R) ∧
  q ≤ (r-l)/2

theorem certify (h : Ready F) (hp : Interior F u) {z : Saved}
    {k : Rate n} {d : Pin} {l r q : ℚ}
    (hh : Full F b k d l r q) (hr : Rounds l r z) :
    Certified F b.atom l r q z := by
  obtain ⟨hc,hm,he⟩ := report h hp hh
  exact ⟨hc,rounded hr hc,hm,he⟩

theorem certify_upper (h : Ready F) (hp : Feasible F u) {z : Saved}
    {k : Rate n} {l r : ℚ}
    (hh : Priced F b k ∧ low F k = l ∧ high F k = r) (hr : Rounds l r z) :
    Covered F b.atom z :=
  rounded hr (result h hp hh.1 hh.2.1 hh.2.2)

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.rounded
#print axioms Kasumi.Impact.Port.Hull.certify
#print axioms Kasumi.Impact.Port.Hull.certify_upper
