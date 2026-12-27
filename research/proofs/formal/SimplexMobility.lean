import SimplexMeasures
import SimplexGraph

/-! Inverse normal inertia used by the face solve. Both incidences use
one owner's quadrature area, even if their parameterizations differ. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} [Fintype C] [DecidableEq C] {π : Pairs C I}
  {W r t : Occurrence C I → ℝ} {p q : C → ℝ}

def cellSum (π : Pairs C I) (vol : C → ℝ) (z : Occurrence C I) :=
  if π z = z then vol z.1 else vol z.1 + vol (π z).1

def opening (free : Occurrence C I → Bool) (z : Occurrence C I) : ℝ :=
  if free z then 1 else 0

def inverseInertia (π : Pairs C I) (free : Occurrence C I → Bool)
    (owner : Occurrence C I → Occurrence C I) (area : Occurrence C I → ℝ)
    (vol : C → ℝ) (z : Occurrence C I) :=
  if free z then ((Fintype.card I : ℝ)+1) * (area (owner z))^2 / cellSum π vol z else 0

omit [Fintype C] [Fintype I] in
theorem sum_cells_pos (π : Pairs C I) {vol : C → ℝ} (hv : ∀ i, 0 < vol i)
    (z : Occurrence C I) : 0 < cellSum π vol z := by
  unfold cellSum
  split
  · exact hv _
  · exact add_pos (hv _) (hv _)

omit [Fintype C] [Fintype I] in
theorem sum_cells_symmetric (hp : ∀ z, π (π z) = z) (vol : C → ℝ) (z : Occurrence C I) :
    cellSum π vol (π z) = cellSum π vol z := by
  by_cases h : π z = z
  · rw [h]
  · simp [cellSum,h,hp,Ne.symm h,add_comm]

omit [Fintype C] [Fintype I] [DecidableEq C] [DecidableEq I] in
theorem reachable_strengthen {W H : Occurrence C I → ℝ} (h : ∀ z, 0 < W z → 0 < H z)
    {c : C} (hr : Reaches π W c) : Reaches π H c := by
  induction hr with
  | outlet z hw hz => exact .outlet z (h z hw) hz
  | step z hw hz _ ih => exact .step z (h z hw) hz ih

omit [Fintype C] in
theorem grounded_inertia {vol : C → ℝ} {area : Occurrence C I → ℝ}
    {owner : Occurrence C I → Occurrence C I} {free : Occurrence C I → Bool}
    (hp : ∀ z, π (π z) = z) (ho : ∀ z, owner (π z) = owner z)
    (hf : ∀ z, free (π z) = free z) (hpath : ∀ i, Reaches π (opening free) i)
    (hv : ∀ i, 0 < vol i) (ha : ∀ z, 0 < area z) :
    Grounded π (inverseInertia π free owner area vol) := by
  have he (z : Occurrence C I) (hz : free z = true) :
      0 < inverseInertia π free owner area vol z := by
    rw [inverseInertia,if_pos hz]
    exact div_pos (mul_pos (by positivity) (pow_pos (ha _) _)) (sum_cells_pos π hv _)
  refine ⟨hp,fun z => ?_,fun z => ?_,fun i => reachable_strengthen ?_ (hpath i)⟩
  · simp only [inverseInertia,ho,hf,sum_cells_symmetric hp]
  · by_cases h : free z = true
    · exact (he z h).le
    · simp [inverseInertia,h]
  · intro z h
    apply he z
    by_contra hn
    simp [opening,hn] at h

omit [Fintype C] in
theorem geometric_inertia {vol : C → Scalar I} {A : C → Tensor I} {F : C → Field I}
    {a m : ℕ} {V : Volume I a} {R : Rule I m}
    {owner : Occurrence C I → Occurrence C I} {free : Occurrence C I → Bool}
    (hp : ∀ z, π (π z) = z) (ho : ∀ z, owner (π z) = owner z)
    (hf : ∀ z, free (π z) = free z) (hpath : ∀ i, Reaches π (opening free) i)
    (hg : ∀ i, Geometry (F i) (A i) (vol i)) (hz : ∀ i x, Inside x → 0 < vol i x)
    (hv : PositiveVolume V) (hr : PositiveFace R) :
    Grounded π (inverseInertia π free owner
      (fun z => discreteArea R (A z.1) z.2) (fun i => integrate V (vol i))) :=
  grounded_inertia hp ho hf hpath (fun i => measured_volume (hz i) hv)
    (fun z => measured_area (hg z.1) (hz z.1) hr z.2)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.sum_cells_pos
#print axioms Kasumi.Simplex.sum_cells_symmetric
#print axioms Kasumi.Simplex.reachable_strengthen
#print axioms Kasumi.Simplex.grounded_inertia
#print axioms Kasumi.Simplex.geometric_inertia
