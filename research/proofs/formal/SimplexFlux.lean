import SimplexAreaExpansion

/-! Exact numerators for oriented integrated P2 velocity. The integer
control table, with a single orientation sign per face, recovers the
real integral defining the pressure graph right-hand side. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]


variable {α : Type} [Fintype α] {n : ℕ} {σ s t : ℝ}

def units2 (J : Corners Plane ℤ) (e : Labels Plane) (a : α → Slot Plane) (V : α → Plane → ℤ) :=
  flipInt (side2 (localInt J e)) *
    integerTable (e (some 1)) (facePowers2 e) (rotated (localInt J e)) a V

def units3 (J : Corners Space ℤ) (e : Labels Space) (a : α → Slot Space) (V : α → Space → ℤ) :=
  flipInt (side3 (localInt J e)) *
    integerTable (e (some 2)) (facePowers3 e) (products (localInt J e)) a V

omit [DecidableEq I] in
theorem remap_surjective (e : Labels I) : Function.Surjective (remap e) :=
  fun y => ⟨remap e.symm y,remap_inverse e.symm y⟩

theorem flux2 (R : Rule Plane n) (hn : 4 ≤ n)
    {F u : Field Plane} {J : Corners Plane ℤ} (e : Labels Plane)
    (hF : ∀ i, Poly 2 (F i)) (hσ : σ = 1 ∨ σ = -1) (hp : 0 < σ * det2 F (knot (e none)))
    (hs : 0 < s) (hJ : Scaled F J s) (a : α → Slot Plane) (V : α → Plane → ℤ)
    (hv : ∀ i x, integerTrace a V i x = t * u i x) :
    (units2 J e a V : ℝ) = fact 4 * (s*t) *
      rate R (applyMatrix (fun i j y => σ * adj2 F i j y) u) (e (some 1)) := by
  rw [units2,Int.cast_mul,side2_flip hs hJ hF]
  symm
  refine integer_table R (by simpa using hn) _ _ (face_total2 e) _ a V _ _ _ ?_
  intro y
  obtain ⟨x,rfl⟩ := remap_surjective e y
  rw [outward2 hF e hσ hp,area_terms2 hF,mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_left_comm,← rotated_component hJ e r (w := fun i => integerTrace a V i (remap e x))
    (t := t) (v := point u (remap e x)) (fun i => hv i _)]

theorem flux3 (R : Rule Space n) (hn : 5 ≤ n)
    {F u : Field Space} {J : Corners Space ℤ} (e : Labels Space)
    (hF : ∀ i, Poly 2 (F i)) (hσ : σ = 1 ∨ σ = -1) (hp : 0 < σ * det3 F (knot (e none)))
    (hs : 0 < s) (hJ : Scaled F J s) (a : α → Slot Space) (V : α → Space → ℤ)
    (hv : ∀ i x, integerTrace a V i x = t * u i x) :
    (units3 J e a V : ℝ) = fact 6 * (s^2*t) *
      rate R (applyMatrix (fun i j y => σ * adj3 F i j y) u) (e (some 2)) := by
  rw [units3,Int.cast_mul,side3_flip hs hJ hF]
  symm
  refine integer_table R (by simpa using hn) _ _ (face_total3 e) _ a V _ _ _ ?_
  intro y
  obtain ⟨x,rfl⟩ := remap_surjective e y
  rw [outward3 hF e hσ hp,area_terms3 hF,mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_left_comm,← products_component hJ e r (w := fun i => integerTrace a V i (remap e x))
    (t := t) (v := point u (remap e x)) (fun i => hv i _)]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.remap_surjective
#print axioms Kasumi.Simplex.flux2
#print axioms Kasumi.Simplex.flux3
