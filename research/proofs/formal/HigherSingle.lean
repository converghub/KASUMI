import HigherJoint

/-! A single choice made before observing the data is sufficient for every time schedule, simultaneously for all six output tolerances in the max norm. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {F : ι → Jet} {U : Set (ι → ℝ)} {e : ι → ℝ}

open Kasumi.PressureScan Kasumi.BuriedFV
variable {τ m : ι → ℝ} {r t : ℝ} {H : List ℝ} {d : History a (N-1)}
variable (D₀ : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def solo (D : Jet) (_ : Unit) := D
def single (x : ℝ) (_ : Unit) := x

theorem limit_single (hD : Probe a N D) (hn : 2≤N) (hx : 0≤x) :
    radiusPoint a N (solo D) (box (single x))=limit a N D x := by
  obtain ⟨_,he⟩ := champion (F:=solo D) (e:=single x) (fun _ => hD) hn (fun _ => hx)
  exact he

theorem best [Finite ι] [Nonempty ι] (hn : 2≤N) (h : ∀ i, Probe a N (F i)) (he : ∀ i, 0≤e i) :
    ∃ i, ∀ t, cost a N F (box e) t = cost a N (solo (F i)) (box (single (e i))) t := by
  obtain ⟨i,hi⟩ := champion h hn he
  exact ⟨i,fun t => by rw [cost,cost,limit_single (h i) hn (he i),hi]⟩

theorem one_suffices [Finite ι] [Nonempty ι] (ha : a.lo<a.hi) (hn : 2≤N)
    (h : ∀ i, Probe a N (F i)) (he : ∀ i, 0≤e i) :
    ∃ i, ∀ τ : ι → ℝ, (∀ j, 0≤τ j) → ∀ H, Schedule a H → ∀ r,
      (∃ Z, uniform D₀ g y₀ α L hL a N F τ (box e) H r Z) ↔
      (∃ Z, uniform D₀ g y₀ α L hL a N (solo (F i)) (single (τ i)) (box (single (e i))) H r Z) := by
  obtain ⟨i,hi⟩ := best hn h he
  refine ⟨i,fun τ ht K hs r => ?_⟩
  rw [joint D₀ g y₀ α L hL ha hn h (box_noise he) ht hs,hi]
  exact (joint D₀ g y₀ α L hL ha hn (F:=solo (F i)) (fun _ => h i)
    (box_noise (e:=single (e i)) (fun _ => he i)) (τ:=single (τ i)) (fun _ => ht i) hs).symm

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.limit_single
#print axioms Kasumi.Buried.Moment.Higher.best
#print axioms Kasumi.Buried.Moment.Higher.one_suffices
