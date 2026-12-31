import ImpactAdaptiveWeights
import ImpactHullQueries

/-! Off-path answers may be completed separately for each candidate state. Only queries actually made on this path must return the same value. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

open Atlas.Cylinder Hull.Acquisition
variable {Q J : Type} {n : ℕ} {A : Q → (J → ℝ) →ₗ[ℝ] ℝ}
variable {G : Fin 8 → (J → ℝ) →ₗ[ℝ] ℝ} {e y : Q → ℝ} {x v : J → ℝ}
variable {U : Set (J → ℝ)} {tr : Survey Q n} {R : EightVector} {a : ℝ}


def Accurate (A : Q → (J → ℝ) →ₗ[ℝ] ℝ) (G : Fin 8 → (J → ℝ) →ₗ[ℝ] ℝ)
    (e : Q → ℝ) (U : Set (J → ℝ)) (tr : Survey Q n) (R : EightVector) :=
  ∀ x ∈ U, ∀ y, (∀ i, |y i - A i x| ≤ e i) → ∀ j, |surveyRun y tr j - G j x| ≤ R j

def Room (G : Fin 8 → (J → ℝ) →ₗ[ℝ] ℝ) (U : Set (J → ℝ)) (x : J → ℝ) (a : ℝ) :=
  ∀ v, (∀ j, |G j v| ≤ a) → x+v ∈ U

def Exact (A : Q → (J → ℝ) →ₗ[ℝ] ℝ) (x : J → ℝ) (i : Q) := A i x

def offset (A : Q → (J → ℝ) →ₗ[ℝ] ℝ) (x : J → ℝ) (y : Q → ℝ) (i : Q) :=
  y i - A i x

def bias (G : Fin 8 → (J → ℝ) →ₗ[ℝ] ℝ) (x : J → ℝ) (y : Q → ℝ)
    (tr : Survey Q n) (j : Fin 8) := surveyRun y tr j - G j x

theorem local_bound (hc : Accurate A G e U tr R) (he : ∀ i, 0 ≤ e i)
    (hx : x+v ∈ U) (hv : ∀ i ∈ used y tr, |A i v - offset A x y i| ≤ e i) (j : Fin 8) :
    |G j v - bias G x y tr j| ≤ R j := by
  classical
  let u (i : Q) := if i ∈ used y tr then y i else A i (x+v)
  have hu (i : Q) : |u i - A i (x+v)| ≤ e i := by
    by_cases h : i ∈ used y tr
    · have ha : u i - A i (x+v) = -(A i v - offset A x y i) := by
        simp only [u,h,if_true,map_add,offset]
        ring
      rw [ha,abs_neg]
      exact hv i h
    simpa only [u,if_neg h,sub_self,abs_zero] using he i
  have hi := (same_path y u tr fun i h => (if_pos ((used_iff y tr).mpr h)).symm).2
  have hz := hc _ hx u hu j
  rw [←hi,map_add] at hz
  rw [bias,show G j v-(surveyRun y tr j-G j x) =
    -(surveyRun y tr j-(G j x+G j v)) by ring,abs_neg]
  exact hz

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.local_bound
