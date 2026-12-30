import ImpactHullExtrema

/-! The eight outputs belong to one signed energy identity. All error intervals apply simultaneously to the same physical trial and the same stopped solver. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}

variable {F : Frame n} {b : Probe} {u v : QHeat} {w : Fin n → ℚ} {c R : ℝ}

open Coupled Atlas Atlas.Realization
open Crossing (Profile Params)
open Rail (Rig)
open Rim (Arc)


variable {s : Setting} {r : Rig} {g : Profile} {T : ℝ}

def balance (s : Setting) (T : ℝ) (r : Rig) (g : Profile) (d : Grid) :=
  let u := amplitude r s.first s.last
  let h := meshStep T d.n
  let z := numerical u (mesh d.m (strength r s.first s.last)) r.d.ν r.d.k T h (approx u h d.j)
  Balance.reading z d.n (report r g s.arc s.boost T s.first s.last)

theorem account (ht : Trial s T x r g) (d : Grid) :
    (∑ i : Fin 8, signal s T r g (.slot d i)) = balance s T r g d ∧
    signal s T r g (.delta d) = ∑ i : Fin 3, signal s T r g (.slot d (![5,6,7] i)) := by
  have h := (show Experiment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ from ht).field
  have hv := h.valid.trans (min_le_left _ _)
  refine ⟨band_sum g s.boost h.fixed h.range h.time hv d.layers d.steps d.j,?_⟩
  rw [signal,read_sum g s.boost h.fixed h.range h.time hv d.layers d.steps,Fin.sum_univ_three]
  rfl

def allRows (d : Grid) (bands : Fin 8 → Box) (i : Fin 8) : Probe :=
  ⟨.slot d i,bands i⟩

theorem joint (h : Ready F) (hu : Feasible F u) (d : Grid)
    (bands : Fin 8 → Box) (k : Fin 8 → Rate n)
    (hk : ∀ i, Priced F (allRows d bands i) (k i))
    (ht : Trial s F.t x r g) (ho : Obs F s r g) :
    (∑ i : Fin 8, signal s F.t r g (.slot d i)) = balance s F.t r g d ∧
    signal s F.t r g (.delta d) = ∑ i : Fin 3, signal s F.t r g (.slot d (![5,6,7] i)) ∧
    ∀ i, signal s F.t r g (.slot d i) ∈ Icc (low F (k i):ℝ) (high F (k i):ℝ) := by
  refine ⟨(account ht d).1,(account ht d).2,fun i => ?_⟩
  rw [response ht]
  exact interval h hu (hk i) (in_range ht) ((obs ht).mp ho)

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.account
#print axioms Kasumi.Impact.Port.Hull.joint
