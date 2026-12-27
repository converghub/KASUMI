import SimplexForce

/-! Nodal input scaling and orientation-aware global assembly. The common
positive denominator is the nodal lattice scale times 2(d+4)!. The
formula is for fixed velocities and a single reaction component. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {E K α : Type} [Fintype E] [DecidableEq E] [Fintype K] [Fintype α]

def localUnits (s : α → Slot I) (p q : α → ℤ) (f : Side I) : ℤ :=
  ∑ j, q j * ∑ i, p i * forceTensor f (s i) (s j)

def toReal {α : Type} (p : α → ℤ) (i : α) := (p i : ℝ)

theorem local_units_scale (s : α → Slot I) (p Q : α → ℤ) {q : α → ℝ}
    {scale : ℝ} (hQ : ∀ j, (Q j : ℝ) = scale*q j) (f : Side I) :
    (localUnits s p Q f : ℝ) =
      scale * tensorDen (Fintype.card I) * forceLoad s (toReal p) q f := by
  have hd : (tensorDen (Fintype.card I) : ℝ) ≠ 0 := by
    simp [tensorDen,Nat.factorial_ne_zero]
  simp only [localUnits,Int.cast_sum,Int.cast_mul,hQ,forceLoad,toReal,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  field_simp
  ring

structure Incidence (I K E : Type) where
  edge : K → Side I → E
  side : K → Side I → ℤ

def localChange (B : Incidence I K E) (raw input : E → ℝ) (k : K) (f : Side I) :=
  (B.side k f : ℝ) * (input (B.edge k f) - raw (B.edge k f))

def assemblyUnits (B : Incidence I K E) (U : K → Side I → ℤ) (e : E) : ℤ :=
  ∑ k, ∑ f, if B.edge k f = e then B.side k f * U k f else 0

omit [DecidableEq I] in
theorem assembly_dot (B : Incidence I K E) (U : K → Side I → ℤ) (P Q : E → ℝ) :
    (∑ e, (P e-Q e) * (assemblyUnits B U e : ℝ)) =
      ∑ k, ∑ f, (P (B.edge k f)-Q (B.edge k f)) * (B.side k f : ℝ) * (U k f : ℝ) := by
  simp only [assemblyUnits,Int.cast_sum,apply_ite (fun z : ℤ => (z : ℝ)),Int.cast_mul,
    Int.cast_zero,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  simp [mul_assoc]

variable {n m b : ℕ}

def cellResponse (V : Volume I n) (R : Rule I b) (ext : K → Finset (Side I))
    (s : K → α → Slot I) (p : K → α → ℤ) (q : K → α → ℝ)
    (v : K → Field I) (c : K → Index I m → ℝ) (B : Incidence I K E)
    (raw input : E → ℝ) (k : K) :=
  reaction V R (ext k) (updated (v k) (localChange B raw input k) (c k))
    (trial (s k) (toReal (p k))) (trial (s k) (q k))

theorem global_response (V : Volume I n) (hn : 4 ≤ n) (R : Rule I b)
    (ext : K → Finset (Side I)) (s : K → α → Slot I)
    (p W : K → α → ℤ) {q : K → α → ℝ} {scale : ℝ}
    (hW : ∀ k j, (W k j : ℝ) = scale*q k j) (v : K → Field I)
    (c : K → Index I m → ℝ) (B : Incidence I K E) (raw P Q : E → ℝ)
    (hb : ∀ k, FixedBoundary (ext k) (trial (s k) (toReal (p k))) (trial (s k) (q k))
      (localChange B raw P k) (localChange B raw Q k)) :
    scale * tensorDen (Fintype.card I) *
      ((∑ k, cellResponse V R ext s p q v c B raw P k) -
       (∑ k, cellResponse V R ext s p q v c B raw Q k)) =
    ∑ e, (P e-Q e) * (assemblyUnits B (fun k => localUnits (s k) (p k) (W k)) e : ℝ) := by
  rw [assembly_dot,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold cellResponse
  rw [frozen_force V hn R _ _ _ _ _ _ _ _ (hb k),mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [local_units_scale _ _ _ (hW k)]
  unfold localChange
  ring

end Kasumi.Simplex

#print axioms Kasumi.Simplex.local_units_scale
#print axioms Kasumi.Simplex.assembly_dot
#print axioms Kasumi.Simplex.global_response
