import ImpactDiffuseFrontShearResolution

/-!
A single table for all lateral positions. Its n temperature probes lie strictly inside a fixed
entropy interval of length log 4, translated by the known anchor. The zero at the bottom is a
lower bound only. The top temperature is known exactly. Neither endpoint is sampled.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Real

def meshWidth (n : ℕ) := log 4 / (n+1 : ℝ)
def levelAt (D : Regime) (n i : ℕ) := stopEntropy D - log 4 + i * meshWidth n
def siteAt (D : Regime) (n : ℕ) (i : Fin n) := isochore D (levelAt D n (i.val+1))
def readings (D : Regime) (G : Plane → ℝ) (n : ℕ) (i : Fin n) :=
  tval G (siteAt D n i) / D.gain
def pad {n : ℕ} (q : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => if hi : i < n then q ⟨i,hi⟩ else 1

variable (D : Regime) (G : Plane → ℝ) (n : ℕ) (i : ℕ)

theorem mesh_positive : 0 < meshWidth n := div_pos (log_pos (by norm_num)) (by positivity)

theorem mesh_step : levelAt D n (i+1) - levelAt D n i = meshWidth n := by
  simp [levelAt]
  ring

theorem levels_increasing : StrictMono (levelAt D n) :=
  strictMono_nat_of_lt_succ fun j => sub_pos.mp
    ((mesh_step D n j).symm ▸ mesh_positive n)

theorem upper_level : levelAt D n (n+1) = stopEntropy D := by
  rw [levelAt,Nat.cast_add,Nat.cast_one,meshWidth,mul_div_cancel₀ _ (by positivity),sub_add_cancel]

theorem lower_level (y : ℝ) : levelAt D n 0 < ent D false y := by
  simp only [levelAt,Nat.cast_zero,zero_mul,add_zero]
  have h := (width_bounds D y).2
  rw [width] at h
  linarith only [h]

theorem grid_interior (j : Fin n) :
    siteAt D n j 0 = D.r⁻¹ ∧ siteAt D n j 1 ∈ Ioo (stopEntropy D - log 4) (stopEntropy D) := by
  refine ⟨rfl,?_,?_⟩
  · have he : levelAt D n 0 = stopEntropy D - log 4 := by simp [levelAt]
    rw [←he]
    exact levels_increasing D n (Nat.succ_pos j.val)
  rw [←upper_level D n]
  exact levels_increasing D n (Nat.succ_lt_succ j.isLt)

theorem grid_injective : Function.Injective (siteAt D n) := by
  intro j k he
  exact Fin.ext (Nat.succ.inj ((levels_increasing D n).injective
    (congrArg (fun p : Plane => p 1) he : levelAt D n (j.val+1) = levelAt D n (k.val+1))))

theorem pad_upper (q : Fin n → ℝ) : pad q (n+1) = 1 := by simp [pad]

theorem pad_error (q p : Fin n → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (h : ∀ j, |q j - p j| ≤ η) : |pad q i - pad p i| ≤ η := by
  cases i with
  | zero => simpa [pad] using hη
  | succ j =>
    by_cases hj : j < n
    · simpa [pad,hj] using h ⟨j,hj⟩
    simpa [pad,hj] using hη

theorem pad_temperature (hg : Common D.toMedium G) (hi : i ≤ n) :
    pad (readings D G n) (i+1) = temperature D G (levelAt D n (i+1)) := by
  rcases hi.eq_or_lt with h|h
  · rw [h,pad_upper,upper_level,temp_anchor hg]
  rw [pad,dif_pos h]
  rfl

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.mesh_positive
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.mesh_step
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.levels_increasing
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.upper_level
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.lower_level
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.grid_interior
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.grid_injective
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pad_upper
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pad_error
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.pad_temperature
