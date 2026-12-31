import ImpactPortMix

/-! A linear isomorphism of the full thermal coordinate space, including arbitrarily small positive width differences. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

def sensor (h p : ℝ) (m n j : ℕ) : Heat →ₗ[ℝ] Heat where
  toFun := mixed h p m n j
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [mixed,samples,total,threshold] <;> ring
  map_smul' := by
    intro t x
    funext i
    fin_cases i <;> simp [mixed,samples,total,threshold] <;> ring

variable {p : ℝ}

theorem sensor_bijective (hp : 0 < p) (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) (hj : 0 < j) :
    Function.Bijective (sensor h p m n j) := by
  have he : Function.LeftInverse (decodeMix h p m n j) (sensor h p m n j) :=
    left_inverse hp hh hm hn hj
  exact ⟨he.injective,LinearMap.injective_iff_surjective.mp he.injective⟩

def restoration (hp : 0 < p) (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) (hj : 0 < j) :=
  (LinearEquiv.ofBijective (sensor h p m n j) (sensor_bijective hp hh hm hn hj)).symm

theorem restore_sensor (hp : 0 < p) (hh : 0 < h) (hm : 0 < m) (hn : 0 < n)
    (hj : 0 < j) (x : Heat) :
    restoration hp hh hm hn hj (sensor h p m n j x) = x :=
  (LinearEquiv.ofBijective _ (sensor_bijective hp hh hm hn hj)).symm_apply_apply _

theorem restore_eq (hp : 0 < p) (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) (hj : 0 < j)
    (y : Heat) : restoration hp hh hm hn hj y = decodeMix h p m n j y := by
  obtain ⟨x,rfl⟩ := (sensor_bijective hp hh hm hn hj).surjective y
  rw [restore_sensor]
  exact (left_inverse hp hh hm hn hj x).symm

def projection (h : ℝ) (m n j : ℕ) : Heat →ₗ[ℝ] Fin 8 → ℝ where
  toFun := lift h m n j
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [lift,space,time] <;> ring
  map_smul' := by
    intro t x
    funext i
    fin_cases i <;> simp [lift,space,time] <;> ring

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.sensor_bijective
#print axioms Kasumi.Impact.Port.restore_sensor
#print axioms Kasumi.Impact.Port.restore_eq
