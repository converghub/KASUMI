import SimplexRoots

/-! Construct the three real weights from the first three moments, and
obtain the rest by the cubic relation at each root. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {C : Cubic} {k n : ℕ}

def jacobiDen (r : Roots C) := (r.y-r.x)*(r.z-r.x)*(r.z-r.y)
def twoRoots (m : ℕ → ℝ) (x y : ℝ) := m 2 - (x+y)*m 1 + x*y*m 0
def interpWeights (m : ℕ → ℝ) (r : Roots C) : Fin 3 → ℝ :=
  ![(r.z-r.y) * twoRoots m r.y r.z / jacobiDen r,
    (r.x-r.z) * twoRoots m r.x r.z / jacobiDen r,
    (r.y-r.x) * twoRoots m r.x r.y / jacobiDen r]

def sequenceMoment (r : Roots C) (w : Fin 3 → ℝ) (a : ℕ) := ∑ i, w i * abscissa r i ^ a

theorem jacobiDen_pos (r : Roots C) : 0 < jacobiDen r := by
  obtain ⟨h₁,h₂⟩ := abscissa_strict r
  exact mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr (h₁.trans h₂))) (sub_pos.mpr h₂)

set_option maxHeartbeats 900000 in
theorem three_moments (m : ℕ → ℝ) (r : Roots C) (a : ℕ) (ha : a ≤ 2) :
    sequenceMoment r (interpWeights m r) a = m a := by
  have hd := (jacobiDen_pos r).ne'
  interval_cases a <;>
    simp [sequenceMoment,interpWeights,abscissa,Fin.sum_univ_three,twoRoots] <;>
    field_simp <;> unfold jacobiDen <;> ring

theorem root_recurrence (r : Roots C) (w : Fin 3 → ℝ) (a : ℕ) :
    sequenceMoment r w (a+3) + C.c₂ * sequenceMoment r w (a+2) +
      C.c₁ * sequenceMoment r w (a+1) + C.c₀ * sequenceMoment r w a = 0 := by
  simp only [sequenceMoment,mul_sum,← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  have h := abscissa_root r i
  unfold cubic at h
  simp only [pow_add,pow_one]
  linear_combination w i * (abscissa r i)^a * h

def gaussWeights (k : ℕ) (r : Roots C) := interpWeights (fun a => betaMoment k a 0) r

theorem gauss_moments (r : Roots C) (ho : orthogonal k C) (a : ℕ) (ha : a ≤ 5) :
    sequenceMoment r (gaussWeights k r) a = betaMoment k a 0 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a ≤ 2
    · exact three_moments (fun j => betaMoment k j 0) r a h
    let b := a - 3
    have hb : b+3 = a := by unfold b; omega
    have he := root_recurrence r (gaussWeights k r) b
    rw [hb,ih (b+2) (by omega) (by omega),ih (b+1) (by omega) (by omega),
      ih b (by omega) (by omega)] at he
    have hw := ho b (by omega)
    rw [hb] at hw
    linarith

def gaussian (r : Roots C) (ho : orthogonal k C) : Segment (Fin 3) k 5 where
  t := abscissa r
  w := gaussWeights k r
  inside := abscissa_inside r
  moments := gauss_moments r ho

def jacobiRule (hk : 1 ≤ k) (hmax : k ≤ 3) : Segment (Fin 3) k 5 :=
  gaussian (Classical.choice (jacobi_roots hk hmax)) (orthogonal_jacobi hk hmax)

def restrictSegment {α : Type} [Fintype α] (R : Segment α k 5) (hn : n ≤ 5) : Segment α k n :=
  ⟨R.t,R.w,R.inside,fun a h => R.moments a (h.trans hn)⟩

def uniform3 := jacobiRule (k := 1) (by decide) (by decide)
def collapsed3 := jacobiRule (k := 2) (by decide) (by decide)
def height3 := jacobiRule (k := 3) (by decide) (by decide)

def planeFaces : Faces Plane :=
  edgeRule (restrictSegment uniform3 (n := 3) (by decide))

def spaceFaces : Faces Space :=
  areaRule (restrictSegment collapsed3 (n := 4) (by decide))
           (restrictSegment uniform3 (n := 4) (by decide))

end Kasumi.Simplex

#print axioms Kasumi.Simplex.jacobiDen_pos
#print axioms Kasumi.Simplex.three_moments
#print axioms Kasumi.Simplex.root_recurrence
#print axioms Kasumi.Simplex.gauss_moments
