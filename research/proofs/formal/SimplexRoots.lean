import SimplexDuffy
import Mathlib.Tactic.IntervalCases

/-! Existence of the three ordered nodes for each of the shifted Jacobi
weights used in dimensions one through three, with rational isolation.
The displayed monic cubics are orthogonal to 1, t and t² for the indicated
normalized weight. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

structure Cubic where
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ

def cubic (C : Cubic) (t : ℝ) := t^3 + C.c₂ * t^2 + C.c₁ * t + C.c₀

def jacobi (k : ℕ) : Cubic :=
  if k = 1 then ⟨-1/20,3/5,-3/2⟩ else
  if k = 2 then ⟨-1/35,3/7,-9/7⟩ else ⟨-1/56,9/28,-9/8⟩

def orthogonal (k : ℕ) (C : Cubic) :=
  ∀ a : ℕ, a ≤ 2 →
    betaMoment k (a+3) 0 + C.c₂ * betaMoment k (a+2) 0 +
      C.c₁ * betaMoment k (a+1) 0 + C.c₀ * betaMoment k a 0 = 0

structure Roots (C : Cubic) where
  x : ℝ
  y : ℝ
  z : ℝ
  hx : 0 < x ∧ x < 1/3
  hy : 1/3 < y ∧ y < 2/3
  hz : 2/3 < z ∧ z < 1
  rx : cubic C x = 0
  ry : cubic C y = 0
  rz : cubic C z = 0

variable {k : ℕ}

theorem orthogonal_jacobi (hk : 1 ≤ k) (hmax : k ≤ 3) : orthogonal k (jacobi k) := by
  intro a ha
  interval_cases k <;> interval_cases a <;>
    norm_num [jacobi,betaMoment,fact,Nat.factorial]

theorem jacobi_sign (hk : 1 ≤ k) (hmax : k ≤ 3) :
    cubic (jacobi k) 0 < 0 ∧ 0 < cubic (jacobi k) (1/3) ∧
    cubic (jacobi k) (2/3) < 0 ∧ 0 < cubic (jacobi k) 1 := by
  interval_cases k <;> norm_num [jacobi,cubic]

theorem jacobi_roots (hk : 1 ≤ k) (hmax : k ≤ 3) : Nonempty (Roots (jacobi k)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := jacobi_sign hk hmax
  have hc : Continuous (cubic (jacobi k)) := by unfold cubic; continuity
  obtain ⟨x,hx,rx⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 1/3 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨h₁,h₂⟩)
  obtain ⟨y,hy,ry⟩ := intermediate_value_Ioo' (show (1/3 : ℝ) ≤ 2/3 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨h₃,h₂⟩)
  obtain ⟨z,hz,rz⟩ := intermediate_value_Ioo (show (2/3 : ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨h₃,h₄⟩)
  exact ⟨⟨x,y,z,hx,hy,hz,rx,ry,rz⟩⟩

def abscissa {C : Cubic} (r : Roots C) : Fin 3 → ℝ := ![r.x,r.y,r.z]

theorem abscissa_inside {C : Cubic} (r : Roots C) (i : Fin 3) :
    0 ≤ abscissa r i ∧ abscissa r i ≤ 1 := by
  fin_cases i <;> simp [abscissa] <;> constructor <;> linarith [r.hx,r.hy,r.hz]

theorem abscissa_root {C : Cubic} (r : Roots C) (i : Fin 3) :
    cubic C (abscissa r i) = 0 := by
  fin_cases i
  · exact r.rx
  · exact r.ry
  · exact r.rz

theorem abscissa_strict {C : Cubic} (r : Roots C) : r.x < r.y ∧ r.y < r.z :=
  ⟨r.hx.2.trans r.hy.1,r.hy.2.trans r.hz.1⟩

end Kasumi.Simplex

#print axioms Kasumi.Simplex.orthogonal_jacobi
#print axioms Kasumi.Simplex.jacobi_sign
#print axioms Kasumi.Simplex.jacobi_roots
#print axioms Kasumi.Simplex.abscissa_inside
#print axioms Kasumi.Simplex.abscissa_root
#print axioms Kasumi.Simplex.abscissa_strict
