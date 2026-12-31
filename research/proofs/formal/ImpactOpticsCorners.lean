import ImpactDesignFive

/-! An extra combined row controls the time error for every grid. Bounding the five separate heats and then discarding the correlations would fail for some steps. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder LensExact
open Design (Grid)

variable {p T h ε R : ℝ} {m n j : ℕ} {x y : Heat}

def combo (x : Heat) := x 1+x 2/4-x 3/28

def guard (x : Heat) (R : ℝ) := (∀ i, |x i| ≤ R) ∧ |combo x| ≤ R

theorem segment {a b c : ℝ} (ha : |a| ≤ R) (hb : |a+b| ≤ R) (hc : 0 ≤ c) (hd : c ≤ 1) :
    |a+c*b| ≤ R := by
  rw [abs_le] at ha hb ⊢
  have ht := sub_nonneg.mpr hd
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ha.1 ht,mul_le_mul_of_nonneg_right hb.1 hc]
  linarith only [mul_le_mul_of_nonneg_right ha.2 ht,mul_le_mul_of_nonneg_right hb.2 hc]

theorem lag_guard (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) (hx : guard x R) :
    |time h m n (x 1) (x 2) (x 3)| ≤ R := by
  have hl := (abs_nonneg _).trans (hx.1 0)
  have hs := (speed_bounds hh hn).2.trans_le (min_le_right _ _)
  obtain ⟨hw,hv⟩ := weight_bounds hm hn
  have hf : |x 2/4-x 3/28| ≤ R := by
    obtain ⟨h₂,h₂'⟩ := abs_le.mp (hx.1 2)
    obtain ⟨h₃,h₃'⟩ := abs_le.mp (hx.1 3)
    rw [abs_le]
    constructor <;> linarith only [hl,h₂,h₂',h₃,h₃']
  have hg : |x 1+(x 2/4-x 3/28)| ≤ R := by
    rw [←add_sub_assoc]
    exact hx.2
  rw [time,add_comm]
  apply segment (Design.signed_bound (Design.weight_abs ⟨hw,hv⟩) hf) _ (speed_pos hh hn).le hs.le
  rw [add_comm]
  exact segment (hx.1 1) hg hw.le hv

theorem propagate (hh : 0 < h) (hm : 0 < m) (hn : 0 < n) (j : ℕ) (hx : guard x R)
    (i : Fin 8) : |lift h m n j x i| ≤ R := by
  have hl := (abs_nonneg _).trans (hx.1 0)
  fin_cases i
  · exact hx.1 0
  · exact hx.1 1
  · exact hx.1 2
  · exact hx.1 3
  · exact hx.1 4
  · change |space m (x 2) (x 3)| ≤ _
    rw [space]
    apply Design.signed_bound (by rw [abs_neg]; exact Design.weight_abs (face_bounds hm))
    obtain ⟨h₂,h₂'⟩ := abs_le.mp (hx.1 2)
    obtain ⟨h₃,h₃'⟩ := abs_le.mp (hx.1 3)
    rw [abs_le]
    constructor <;> linarith only [hl,h₂,h₂',h₃,h₃']
  · exact lag_guard hh hm hn hx
  apply Design.signed_bound _ (hx.1 1)
  rw [abs_of_neg (damping_bounds hh hn j).2]
  linarith only [(damping_bounds hh hn j).1,(eps_bounds hh j).2.1]

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.segment
#print axioms Kasumi.Impact.Port.Optics.lag_guard
#print axioms Kasumi.Impact.Port.Optics.propagate
