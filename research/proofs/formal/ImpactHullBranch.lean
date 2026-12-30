import ImpactHullQueries

/-! A pointwise adaptive lower bound. Each direction need only be available on one side. The noise of every individual channel is held fixed throughout the indistinguishable pair. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull.Acquisition
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

local notation "Sensor" => Design.Channel
variable {T p B : ℝ} {n : ℕ} {x z : Heat} {y w e : Sensor → ℝ}
variable {tree : Survey Sensor n} {Q : Type}


def Covers (T p : ℝ) (U : Set Heat) (e : Sensor → ℝ) (tree : Survey Sensor n) (B : ℝ) :=
  ∀ x ∈ U, ∀ y : Sensor → ℝ, (∀ i, |y i-Design.response T p x i| ≤ e i) →
    ∀ j : Fin 5, |surveyRun y tree (j.castLE (by decide))-x j| ≤ B

def Reach (U : Set Heat) (x : Heat) (B : ℝ) :=
  ∀ z : Heat, (∀ i, |z i| ≤ 1) → ∃ t : ℝ, 2*B < |t| ∧ x + t • z ∈ U

theorem rank {U : Set Heat} (ht : Covers T p U e tree B) (hx : x ∈ U)
    (hr : Reach U x B) (hy : ∀ i, |y i-Design.response T p x i| ≤ e i) :
    Function.Injective (route T p (used y tree)) := by
  by_contra hn
  obtain ⟨v,j,hj,hv,hk⟩ := Design.kernel_vector hn
  obtain ⟨t,hd,ha⟩ := hr v hv
  let q := x+t • v
  let a := Design.response T p x
  let b := Design.response T p q
  let u (i) := b i + (y i - a i)
  have hu : ∀ i, |u i-Design.response T p q i| ≤ e i := by
    intro i
    simpa only [u,b,a,add_sub_cancel_left] using hy i
  have he : surveyRun y tree = surveyRun u tree := by
    refine (same_path y u tree ?_).2
    intro i hi
    let L := Design.scalar T p i
    have hv' : L v = 0 := null_readings hk i ((used_iff y tree).mpr hi)
    have hL : b i = a i := by
      change L (x+t • v) = L x
      rw [map_add,map_smul,hv',smul_zero,add_zero]
    rw [show u i = b i+(y i-a i) from rfl,hL,add_sub_cancel]
  have hm := ht q ha u hu j
  rw [←he] at hm
  have hp := ht x hx y hy j
  have hh : q j = x j+t := by simp [q,hj]
  rw [hh] at hm
  exact not_le.mpr hd (abs_le.mpr ⟨by linarith only [abs_le.mp hp,abs_le.mp hm],
    by linarith only [abs_le.mp hp,abs_le.mp hm]⟩)

end Kasumi.Impact.Port.Hull.Acquisition
#print axioms Kasumi.Impact.Port.Hull.Acquisition.rank
