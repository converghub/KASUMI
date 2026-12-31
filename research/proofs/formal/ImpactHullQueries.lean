import ImpactHullSetting

/-! Count only observations actually acquired on this branch of an adaptive decision tree. A termination node contributes no readings irrespective of the unused budget. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull.Acquisition
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

local notation "Sensor" => Design.Channel
variable {T p B : ℝ} {n : ℕ} {x z : Heat} {y w e : Sensor → ℝ}
variable {tree : Survey Sensor n} {Q : Type}


def asked (y : Q → ℝ) : {n : ℕ} → Survey Q n → List Q
  | _, .finish _ => []
  | _, .ask i cont => i :: asked y (cont (y i))

theorem length_le (y : Q → ℝ) (tr : Survey Q n) : (asked y tr).length ≤ n := by
  induction tr with
  | finish => exact Nat.zero_le _
  | ask i cont ih => exact Nat.succ_le_succ (ih (y i))

theorem same_path (y z : Q → ℝ) (tr : Survey Q n)
    (he : ∀ i ∈ asked y tr, y i = z i) :
    asked y tr = asked z tr ∧ surveyRun y tr = surveyRun z tr := by
  induction tr with
  | finish => exact ⟨rfl,rfl⟩
  | ask i cont ih =>
    have hi := he i List.mem_cons_self
    have h := ih (y i) (fun j hj => he j (List.mem_cons_of_mem _ hj))
    rw [asked,asked,surveyRun,surveyRun,←hi,h.1,h.2]
    exact ⟨rfl,rfl⟩

open scoped Classical
def used (y : Q → ℝ) (tr : Survey Q n) := (asked y tr).dedup

theorem used_iff {i : Q} (y : Q → ℝ) (tr : Survey Q n) : i ∈ used y tr ↔ i ∈ asked y tr :=
  List.mem_dedup

theorem used_budget (y : Q → ℝ) (tr : Survey Q n) : (used y tr).length ≤ n :=
  (List.dedup_sublist (l:=asked y tr)).length_le.trans (length_le y tr)

theorem distinct (y : Q → ℝ) (tr : Survey Q n) : (used y tr).Nodup :=
  List.nodup_dedup _

def route (T p : ℝ) (qs : List Sensor) : Heat →ₗ[ℝ] Fin qs.length → ℝ :=
  LinearMap.pi (fun i => Design.scalar T p (qs.get i))

theorem null_readings {qs : List Sensor} (hn : route T p qs z = 0) :
    ∀ i ∈ qs, Design.response T p z i = 0 := by
  intro i hi
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hi
  rw [←hj]
  exact congrFun hn j

end Kasumi.Impact.Port.Hull.Acquisition
#print axioms Kasumi.Impact.Port.Hull.Acquisition.length_le
#print axioms Kasumi.Impact.Port.Hull.Acquisition.same_path
#print axioms Kasumi.Impact.Port.Hull.Acquisition.used_iff
#print axioms Kasumi.Impact.Port.Hull.Acquisition.used_budget
#print axioms Kasumi.Impact.Port.Hull.Acquisition.distinct
#print axioms Kasumi.Impact.Port.Hull.Acquisition.null_readings
