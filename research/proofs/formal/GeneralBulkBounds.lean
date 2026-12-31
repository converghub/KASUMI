import GeneralBulk

/-! Thermal error caused by violations of the seventeen conservative equations.
The extremal statements quantify over independent residual intervals at fixed
coefficients. An estimate for actual regular fields uses only containment. -/
noncomputable section
namespace Kasumi.General.Bulk
open Coupled Finset

/-- Energy, momentum, mass, deformation transport, Piola. -/
abbrev Equation := Unit ⊕ Axis ⊕ Unit ⊕ (Axis × Axis) ⊕ Axis
abbrev Row := Equation → ℝ

theorem equation_count : Fintype.card Equation = 17 := by
  simp [Equation, Axis, Fintype.card_sum, Fintype.card_prod]

def row (e : ℝ) (v : V) (m : ℝ) (A : Mat) (b : V) : Row :=
  Sum.elim (fun _ => e) (Sum.elim v (Sum.elim (fun _ => m)
    (Sum.elim (fun ia => A ia.1 ia.2) b)))

def work (w r : Row) := ∑ i, w i * r i

theorem work_row (e E m M : ℝ) (v V' b B : V) (A C : Mat) :
    work (row e v m A b) (row E V' M C B) =
      e*E + dot v V' + m*M + contract A C + dot b B := by
  simp only [work, row, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, dot, contract, add_assoc]

def Point.residuals (p : Point) : Row :=
  row (divergence p.field.total p.site - p.energyInput)
    (fun i => divergence (p.field.momentum i) p.site - p.force i)
    (divergence p.field.mass p.site)
    (fun i a => divergence (p.field.evolution i a) p.site)
    (fun a => divergence (p.field.column a) p.site)

def coefficients (v : V) (k w : ℝ) (F P : Mat) : Row :=
  row 1 (fun i => -v i) (k - w + contract P F)
    (fun i a => -P i a) (fun a => -(∑ i, v i * P i a))

def Point.weights (p : Point) : Row :=
  coefficients p.velocity (p.field.kinetic p.site) (p.field.W (p.field.F p.site))
    (p.field.F p.site) (gradient p.field.W (p.field.F p.site))

theorem coefficient_work (v : V) (k w : ℝ) (F P : Mat) (e : ℝ) (r : V) (m : ℝ)
    (A : Mat) (b : V) :
    work (coefficients v k w F P) (row e r m A b) =
      e - dot v r + (k - w) * m -
        contract P (fun i a => A i a + b a * v i - m * F i a) := by
  rw [coefficients, work_row]
  have hi : contract P (fun i a => A i a + b a * v i - m * F i a) =
      contract P A + (∑ a, (∑ i, v i * P i a) * b a) - contract P F * m := by
    simp only [contract, sum_mul]
    rw [sum_comm (f := fun a i => v i * P i a * b a)]
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
  rw [hi]
  simp only [dot, contract, neg_mul, sum_neg_distrib]
  ring

namespace Point

theorem defect_work (p : Point) : p.defect = work p.weights p.residuals := by
  rw [Point.weights, Point.residuals, coefficient_work]
  rfl

end Point

def InBox (r c ε : Row) := ∀ i, |r i - c i| ≤ ε i
def radius (w ε : Row) := ∑ i, |w i| * ε i

theorem work_sub (w r c : Row) : work w r - work w c = ∑ i, w i * (r i - c i) := by
  simp only [work, mul_sub, sum_sub_distrib]

theorem work_bound (w : Row) {r c ε : Row} (h : InBox r c ε) :
    |work w r - work w c| ≤ radius w ε := by
  rw [work_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

/-- Every term with nonzero weight must simultaneously reach its correct
endpoint. This is an extra restriction on any physically attainable set. -/
theorem upper_iff (w : Row) {r c ε : Row} (h : InBox r c ε) :
    work w r = work w c + radius w ε ↔
    ∀ i, w i * (r i - c i) = |w i| * ε i := by
  rw [add_comm, ← sub_eq_iff_eq_add, work_sub, radius]
  have hi (i : Equation) (_ : i ∈ univ) : w i * (r i - c i) ≤ |w i| * ε i := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
  simpa only [mem_univ, forall_const] using sum_eq_sum_iff_of_le hi

theorem extreme_pair (w c : Row) {ε : Row} (hε : ∀ i, 0 ≤ ε i) :
    ∃ l r, InBox l c ε ∧ InBox r c ε ∧
      work w l = work w c - radius w ε ∧ work w r = work w c + radius w ε := by
  let r : Row := fun i => c i + if 0 ≤ w i then ε i else -ε i
  let l : Row := fun i => 2 * c i - r i
  have hr : InBox r c ε := by
    intro i
    by_cases h : 0 ≤ w i <;> simp [r, h, abs_of_nonneg (hε i)]
  have hl : InBox l c ε := by
    intro i
    rw [show l i - c i = -(r i - c i) by unfold l; ring, abs_neg]
    exact hr i
  have hi : work w r = work w c + radius w ε := by
    apply (upper_iff w hr).mpr
    intro i
    by_cases h : 0 ≤ w i
    · simp [r, h, abs_of_nonneg h]
    · simp [r, h, abs_of_neg (lt_of_not_ge h)]
  refine ⟨l, r, hl, hr, ?_, hi⟩
  have hd : work w l - work w c = -(work w r - work w c) := by
    rw [work_sub, work_sub, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by unfold l; ring
  linarith only [hd, hi]

theorem guarantee_iff (w c : Row) {ε : Row} (hε : ∀ i, 0 ≤ ε i) (y K : ℝ) :
    (∀ r, InBox r c ε → |work w r - y| ≤ K) ↔ |work w c - y| + radius w ε ≤ K := by
  constructor
  · intro h
    obtain ⟨l, r, hl, hr, ha, hb⟩ := extreme_pair w c hε
    have lo := (abs_le.mp (h l hl)).1
    have hi := (abs_le.mp (h r hr)).2
    apply (le_sub_iff_add_le).mp
    exact abs_le.mpr ⟨by linarith only [lo, ha], by linarith only [hi, hb]⟩
  intro h r hr
  apply (abs_sub_le _ (work w c) _).trans
  rw [add_comm]
  exact (add_le_add le_rfl (work_bound w hr)).trans h

theorem minimax_iff (w c : Row) {ε : Row} (hε : ∀ i, 0 ≤ ε i) (K : ℝ) :
    (∃ y, ∀ r, InBox r c ε → |work w r - y| ≤ K) ↔ radius w ε ≤ K := by
  constructor
  · rintro ⟨y, h⟩
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans ((guarantee_iff w c hε y K).mp h)
  intro h
  exact ⟨work w c, fun _ hr => (work_bound w hr).trans h⟩

theorem unique_minimax (w c : Row) {ε : Row} (hε : ∀ i, 0 ≤ ε i) (y : ℝ) :
    (∀ r, InBox r c ε → |work w r - y| ≤ radius w ε) ↔ y = work w c := by
  rw [guarantee_iff w c hε]
  rw [add_le_iff_nonpos_left, abs_nonpos_iff, sub_eq_zero, eq_comm]

namespace Point

theorem residual_box {p : Point} (h : p.Regular) {c ε : Row}
    (hb : InBox p.residuals c ε) :
    |p.thermalRate - (p.compression + p.viscous + p.energyInput -
      dot p.velocity p.force + work p.weights c)| ≤ radius p.weights ε := by
  rw [Point.residual h, Point.defect_work, add_sub_add_left_eq_sub]
  exact work_bound _ hb

end Point
end Kasumi.General.Bulk
#print axioms Kasumi.General.Bulk.equation_count
#print axioms Kasumi.General.Bulk.work_row
#print axioms Kasumi.General.Bulk.coefficient_work
#print axioms Kasumi.General.Bulk.Point.defect_work
#print axioms Kasumi.General.Bulk.work_sub
#print axioms Kasumi.General.Bulk.work_bound
#print axioms Kasumi.General.Bulk.upper_iff
#print axioms Kasumi.General.Bulk.extreme_pair
#print axioms Kasumi.General.Bulk.guarantee_iff
#print axioms Kasumi.General.Bulk.minimax_iff
#print axioms Kasumi.General.Bulk.unique_minimax
#print axioms Kasumi.General.Bulk.Point.residual_box
