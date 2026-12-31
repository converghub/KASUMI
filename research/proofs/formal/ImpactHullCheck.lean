import ImpactHullEight

/-! Executable finite checks for rational primal, dual and inner witnesses. No optimization procedure is part of the proof runtime. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}

variable {F : Frame n} {b : Probe} {u v : QHeat} {w : Fin n → ℚ} {c R : ℝ}


instance (F : Frame n) : Decidable (Ready F) := by
  unfold Ready
  infer_instance

instance (F : Frame n) (u : QHeat) : Decidable (Feasible F u) := by
  unfold Feasible Pattern Within
  infer_instance

instance (F : Frame n) (u : QHeat) : Decidable (Interior F u) := by
  unfold Interior Pattern Within
  infer_instance

instance (F : Frame n) (w : Fin n → ℚ) : Decidable (Reject F w) := by
  unfold Reject Signed
  infer_instance

instance (F : Frame n) (b : Probe) (s : Rate n) : Decidable (Priced F b s) := by
  unfold Priced Price.Match Within
  infer_instance

instance (F : Frame n) (d : Pin) : Decidable (Pinned F d) := by
  unfold Pinned Closed Within
  infer_instance

def Full (F : Frame n) (b : Probe) (s : Rate n) (d : Pin) (l r q : ℚ) :=
  Priced F b s ∧ Pinned F d ∧ low F s = l ∧ high F s = r ∧ unavoidable b d = q

instance (F : Frame n) (b : Probe) (s : Rate n) (d : Pin) (l r q : ℚ) :
    Decidable (Full F b s d l r q) := by
  unfold Full
  infer_instance

def Exact (F : Frame n) (b : Probe) :=
  (∀ j i, F.lo j i = F.hi j i) ∧ ∀ j, b.lower j = b.upper j

instance (F : Frame n) (b : Probe) : Decidable (Exact F b) := by
  unfold Exact
  infer_instance

theorem exact_rows (he : Exact F b) : F.lo = F.hi ∧ b.lower = b.upper :=
  ⟨funext (fun j => funext (he.1 j)),funext he.2⟩

theorem report (h : Ready F) (hp : Interior F u)
    {s : Rate n} {d : Pin} {l r q : ℚ} (hh : Full F b s d l r q) :
    (∀ m, Physical F m b.atom (((l+r)/2:ℚ):ℝ) (((r-l)/2:ℚ):ℝ)) ∧
    (∀ m, Allowed m → Found F m ∧ ∀ c R, Physical F m b.atom c R → ↑q ≤ R) ∧
    q ≤ (r-l)/2 := by
  obtain ⟨hs,hd,rfl,rfl,rfl⟩ := hh
  obtain ⟨hc,hm,he⟩ := gap h hp hs hd
  exact ⟨physical hc,fun m ha => ⟨(found_iff h ha).mpr (compatible h hp),
    fun c R hh => hm c R ((physical_iff h ha).mp hh)⟩,he⟩

theorem result (h : Ready F) (hp : Feasible F u)
    {s : Rate n} {l r : ℚ}
    (hs : Priced F b s) (hl : low F s = l) (hr : high F s = r) :
    ∀ m, Physical F m b.atom (((l+r)/2:ℚ):ℝ) (((r-l)/2:ℚ):ℝ) := by
  subst l r
  exact physical (price h hp hs)

theorem ruled_out (h : Ready F) (hw : Reject F w) (m : Setting) : ¬ Found F m :=
  fun hh => exclusion h hw (acceptable hh)

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.exact_rows
#print axioms Kasumi.Impact.Port.Hull.report
#print axioms Kasumi.Impact.Port.Hull.result
#print axioms Kasumi.Impact.Port.Hull.ruled_out
