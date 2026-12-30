import ImpactHullRequired

/-! A one-sided reach available even on the attainable shear face. For zero reconstruction error every realized noisy transcript must contain five distinct questions. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull.Acquisition
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

local notation "Sensor" => Design.Channel
variable {T p B : ℝ} {n : ℕ} {x z : Heat} {y w e : Sensor → ℝ}
variable {tree : Survey Sensor n} {Q : Type}


def scaleAt (x : Heat) := min (min (x 0) (x 1)) (min (x 4) ((7*x 2-x 3)/8))

theorem scale_pos (hx : Admissible x) : 0 < scaleAt x :=
  lt_min (lt_min hx.1 hx.2.1)
    (lt_min hx.2.2.2.2.2 (div_pos (sub_pos.mpr hx.2.2.2.2.1) (by norm_num)))

theorem tilt (hx : Admissible x) (hB : 0 ≤ B) (hs : 2*B < scaleAt x) :
    Reach {w | Admissible w} x B := by
  intro v hv
  obtain ⟨t,ht,hδ⟩ := exists_between hs
  have ht' : 0 < t := lt_of_le_of_lt (by positivity) ht
  simp only [scaleAt,lt_min_iff] at hδ
  let s := if 0 ≤ 2*v 3-7*v 2 then t else -t
  have ha : |s| = t := by unfold s; split <;> simp [ht'.le]
  have hu : 0 ≤ s * (2*v 3-7*v 2) := by
    unfold s
    split
    · exact mul_nonneg ht'.le (by assumption)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  refine ⟨s,ha.symm ▸ ht,?_⟩
  have hv' (j) : |s*v j| ≤ t := by
    rw [abs_mul,ha]
    exact mul_le_of_le_one_right ht'.le (hv j)
  have hh : 0 < (x+s • v) 0 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [hδ.1.1,abs_le.mp (hv' 0)]
  have hd : 0 < (x+s • v) 1 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [hδ.1.2,abs_le.mp (hv' 1)]
  have hl : 0 < (x+s • v) 4 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [hδ.2.1,abs_le.mp (hv' 4)]
  have hk : 7*(x+s • v) 2 ≤ 2*(x+s • v) 3 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [hu,hx.2.2.2.1]
  have hc : (x+s • v) 3 < 7*(x+s • v) 2 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [hδ.2.2, abs_le.mp (hv' 2),abs_le.mp (hv' 3)]
  exact ⟨hh,hd,by linarith only [hk,hc],hk,hc,hl⟩

def Required (T p : ℝ) (qs : List Sensor) :=
  Function.Injective (route T p qs) ∧ 5 ≤ qs.length ∧
    .flat ∈ qs ∧ .wide ∈ qs ∧ 3 ≤ (grids qs).length ∧
    Function.Injective (probes T p qs)

theorem required {U : Set Heat} (ht : Covers T p U e tree B) (hx : x ∈ U)
    (hr : Reach U x B) (hy : ∀ i, |y i-Design.response T p x i| ≤ e i) :
    Required T p (used y tree) := by
  have hh := rank ht hx hr hy
  exact ⟨hh,le_of_not_gt (fun hn => Design.short_path hn _ hh),
    (chambers hh).1,(chambers hh).2,three hh,independent hh⟩

theorem every (ht : Covers T p {w | Admissible w} e tree B)
    (hx : Admissible x) (hB : 0 ≤ B) (hs : 2*B < scaleAt x)
    (hy : ∀ i, |y i-Design.response T p x i| ≤ e i) :
    Required T p (used y tree) :=
  required ht hx (tilt hx hB hs) hy

end Kasumi.Impact.Port.Hull.Acquisition
#print axioms Kasumi.Impact.Port.Hull.Acquisition.scale_pos
#print axioms Kasumi.Impact.Port.Hull.Acquisition.tilt
#print axioms Kasumi.Impact.Port.Hull.Acquisition.required
#print axioms Kasumi.Impact.Port.Hull.Acquisition.every
