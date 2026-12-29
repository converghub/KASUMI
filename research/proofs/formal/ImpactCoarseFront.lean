import ImpactCoarseRefine

/-! The jump contribution is not maximal at a half-volume cut when
densities differ. A square remainder gives the optimal coefficient,
the attaining volume ratio, and the cost of a displaced cut. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled MeasureTheory

structure Front where
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  left : 0 < a
  right : 0 < b

variable (D : Front) (L R : ℝ)

def cutMass := D.a * L + D.b * R

def jumpCost := D.a * L * (D.b * R) / cutMass D L R * (D.u - D.v)^2 / 2

def rootSum := Real.sqrt D.a + Real.sqrt D.b

def peak := D.a * D.b / rootSum D ^ 2 * (D.u - D.v)^2 / 2

def imbalance := Real.sqrt D.a * L - Real.sqrt D.b * R

def leftOpt (H : ℝ) := H * Real.sqrt D.b / rootSum D
def rightOpt (H : ℝ) := H * Real.sqrt D.a / rootSum D

theorem root_pos : 0 < rootSum D :=
  add_pos (Real.sqrt_pos_of_pos D.left) (Real.sqrt_pos_of_pos D.right)

theorem peak_nonneg : 0 ≤ peak D :=
  div_nonneg (mul_nonneg (div_nonneg (mul_pos D.left D.right).le (sq_nonneg _))
    (sq_nonneg _)) zero_le_two

theorem peak_positive (h : D.u ≠ D.v) : 0 < peak D :=
  half_pos (mul_pos (div_pos (mul_pos D.left D.right) (sq_pos_of_pos (root_pos D)))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))

theorem optimal_split (H : ℝ) (hh : 0 < H) :
    0 < leftOpt D H ∧ 0 < rightOpt D H ∧ leftOpt D H + rightOpt D H = H ∧
    imbalance D (leftOpt D H) (rightOpt D H) = 0 := by
  refine ⟨div_pos (mul_pos hh (Real.sqrt_pos_of_pos D.right)) (root_pos D),
    div_pos (mul_pos hh (Real.sqrt_pos_of_pos D.left)) (root_pos D),?_,?_⟩
  · rw [leftOpt,rightOpt,←add_div,←mul_add,add_comm (Real.sqrt D.b)]
    exact mul_div_cancel_right₀ _ (root_pos D).ne'
  unfold imbalance leftOpt rightOpt
  ring

theorem gap_square :
    (L + R) * cutMass D L R - L * R * rootSum D ^ 2 = imbalance D L R ^ 2 := by
  unfold cutMass rootSum imbalance
  linear_combination -(L^2+L*R)*Real.sq_sqrt D.left.le -
    (R^2+L*R)*Real.sq_sqrt D.right.le

variable {L R}

theorem cutMass_pos (hl : 0 ≤ L) (hr : 0 ≤ R) (ht : 0 < L + R) :
    0 < cutMass D L R := by
  rcases hl.eq_or_lt with e|e
  · rw [←e,zero_add] at ht
    exact add_pos_of_nonneg_of_pos (mul_nonneg D.left.le hl) (mul_pos D.right ht)
  exact add_pos_of_pos_of_nonneg (mul_pos D.left e) (mul_nonneg D.right.le hr)

theorem exact_gap (hm : 0 < cutMass D L R) :
    peak D * (L + R) - jumpCost D L R =
      peak D * imbalance D L R ^ 2 / cutMass D L R := by
  rw [←gap_square]
  have hp := root_pos D
  unfold peak jumpCost
  field_simp
  ring

theorem jump_nonneg (hl : 0 ≤ L) (hr : 0 ≤ R) : 0 ≤ jumpCost D L R := by
  have ha := D.left
  have hb := D.right
  unfold jumpCost cutMass
  positivity

theorem jump_positive (hl : 0 ≤ L) (hr : 0 ≤ R) (h : D.u ≠ D.v) :
    0 < jumpCost D L R ↔ 0 < L ∧ 0 < R := by
  constructor
  · intro hp
    exact ⟨hl.lt_of_ne (fun e => by rw [←e] at hp; simp [jumpCost] at hp),
      hr.lt_of_ne (fun e => by rw [←e] at hp; simp [jumpCost] at hp)⟩
  rintro ⟨ha,hb⟩
  exact half_pos (mul_pos (div_pos (mul_pos (mul_pos D.left ha) (mul_pos D.right hb))
    (cutMass_pos D hl hr (add_pos ha hb))) (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))

theorem jump_bound (hl : 0 ≤ L) (hr : 0 ≤ R) :
    jumpCost D L R ≤ peak D * (L + R) := by
  rcases (add_nonneg hl hr).eq_or_lt with e|e
  · obtain ⟨rfl,rfl⟩ := (add_eq_zero_iff_of_nonneg hl hr).mp e.symm
    simp [jumpCost]
  have hm := cutMass_pos D hl hr e
  rw [←sub_nonneg,exact_gap D hm]
  exact div_nonneg (mul_nonneg (peak_nonneg D) (sq_nonneg _)) hm.le

theorem jump_equality (hl : 0 ≤ L) (hr : 0 ≤ R) (ht : 0 < L+R) (h : D.u ≠ D.v) :
    jumpCost D L R = peak D * (L + R) ↔
      Real.sqrt D.a * L = Real.sqrt D.b * R := by
  have hm := cutMass_pos D hl hr ht
  rw [eq_comm,←sub_eq_zero,exact_gap D hm]
  simp [hm.ne',(peak_positive D h).ne',imbalance,sub_eq_zero]

theorem peak_attained {H : ℝ} (hh : 0 < H) :
    jumpCost D (leftOpt D H) (rightOpt D H) = peak D * H := by
  obtain ⟨hl,hr,hs,he⟩ := optimal_split D H hh
  have hm := cutMass_pos D hl.le hr.le (hs.symm ▸ hh)
  have hv := exact_gap D hm
  rw [he,hs] at hv
  simpa using (sub_eq_zero.mp (show peak D * H -
    jumpCost D (leftOpt D H) (rightOpt D H) = 0 by simpa using hv)).symm

theorem least_constant :
    IsLeast {C : ℝ | ∀ l r : ℝ, 0 ≤ l → 0 ≤ r → jumpCost D l r ≤ C * (l + r)}
      (peak D) := by
  refine ⟨fun _ _ hl hr => jump_bound D hl hr,?_⟩
  intro C h
  obtain ⟨hl,hr,hs,_⟩ := optimal_split D 1 zero_lt_one
  have hv := h _ _ hl.le hr.le
  rwa [hs,peak_attained D zero_lt_one,mul_one,mul_one] at hv

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.root_pos
#print axioms Kasumi.Impact.Coarse.peak_nonneg
#print axioms Kasumi.Impact.Coarse.peak_positive
#print axioms Kasumi.Impact.Coarse.optimal_split
#print axioms Kasumi.Impact.Coarse.gap_square
#print axioms Kasumi.Impact.Coarse.cutMass_pos
#print axioms Kasumi.Impact.Coarse.exact_gap
#print axioms Kasumi.Impact.Coarse.jump_nonneg
#print axioms Kasumi.Impact.Coarse.jump_positive
#print axioms Kasumi.Impact.Coarse.jump_bound
#print axioms Kasumi.Impact.Coarse.jump_equality
#print axioms Kasumi.Impact.Coarse.peak_attained
#print axioms Kasumi.Impact.Coarse.least_constant
