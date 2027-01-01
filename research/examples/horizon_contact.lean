import horizon_start
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Two disjoint closed cubes within one material region. Their facing
boundaries carry distinct labels, so contact already violates injectivity.
The water and solid masks may be any measurable sets in three dimensions. -/
noncomputable section
namespace Kasumi.FreeBoundary.Horizon.Boxes
open Coupled Set Metric Filter
open scoped Topology NNReal

def e : Vec := Pi.single 0 1

def cube (a : ℝ) : Set Vec := closedBall (a • e) 1

def body (water object : Set Vec) (hw : MeasurableSet water)
    (ho : MeasurableSet object) : Body where
  region := cube (-2) ∪ cube 2
  compact := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  full := by
    have h (a : ℝ) {R : Set Vec} (hs : cube a ⊆ R) : cube a ⊆ closure (interior R) := by
      have hh := closure_mono (interior_mono hs)
      rw [cube,interior_closedBall _ one_ne_zero,closure_ball _ one_ne_zero] at hh
      exact hh
    exact union_subset (h _ subset_union_left) (h _ subset_union_right)
  water := water
  object := object
  wet := hw
  hard := ho
  liquidExtra := 1
  solidExtra := 2
  rigidity := 1
  pressure := 1
  positive := one_pos

variable {water object : Set Vec} (hw : MeasurableSet water) (ho : MeasurableSet object)

theorem norm_e : ‖e‖ = 1 := by rw [e,Pi.norm_single,norm_one]

theorem faces : -e ∈ (body water object hw ho).region ∧
    e ∈ (body water object hw ho).region := by
  refine ⟨Or.inl ?_,Or.inr ?_⟩
  · rw [cube,mem_closedBall,dist_eq_norm,neg_smul,two_smul,
      show -e - -(e + e) = e by abel,norm_e]
  · rw [cube,mem_closedBall,dist_eq_norm,two_smul,
      show e - (e + e) = -e by abel,norm_neg,norm_e]

theorem nonempty : (body water object hw ho).region.Nonempty := ⟨e,(faces hw ho).2⟩

theorem gap {x : Vec} (hx : x ∈ (body water object hw ho).region) :
    x 0 ≤ -1 ∨ 1 ≤ x 0 := by
  have h (a : ℝ) (ha : x ∈ cube a) : |x 0 - a| ≤ 1 := by
    rw [cube,mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg zero_le_one] at ha
    simpa [Real.norm_eq_abs,e] using ha 0
  rcases hx with hl | hr
  · left
    linarith [(abs_le.mp (h (-2) hl)).2]
  · right
    linarith [(abs_le.mp (h 2 hr)).1]

/-- The transition lies in the empty gap, away from both faces. -/
def v (U : ℝ) (x : Vec) : Vec :=
  ((1 - 2 * Real.smoothTransition (x 0 + 1/2)) * U) • e

theorem left (U : ℝ) {x : Vec} (hx : x 0 < -1/2) : v U x = U • e := by
  rw [v,Real.smoothTransition.zero_of_nonpos (show x 0 + 1/2 ≤ 0 by linarith),
    mul_zero,sub_zero,one_mul]

theorem right (U : ℝ) {x : Vec} (hx : 1/2 < x 0) : v U x = (-U) • e := by
  rw [v,Real.smoothTransition.one_of_one_le (show 1 ≤ x 0 + 1/2 by linarith),
    show (1 - 2 * 1) * U = -U by ring]

theorem speed (U : ℝ) {x : Vec} (hx : x ∈ (body water object hw ho).region) :
    ‖v U x‖ = |U| := by
  rcases gap hw ho hx with hl | hr
  · rw [left U (x := x) (by linarith),norm_smul,norm_e,mul_one,Real.norm_eq_abs]
  · rw [right U (x := x) (by linarith),norm_smul,norm_e,mul_one,norm_neg,Real.norm_eq_abs]

theorem flat (U : ℝ) :
    (body water object hw ho).region ⊆ interior {x | spatial (v U) x = 0} := by
  have h (S : Set Vec) (hs : IsOpen S) (u : Vec) (hu : ∀ x ∈ S, v U x = u) :
      S ⊆ interior {x | spatial (v U) x = 0} := by
    apply interior_maximal _ hs
    intro x hx
    have he : v U =ᶠ[𝓝 x] fun _ => u := by
      filter_upwards [hs.mem_nhds hx] with y hy using hu y hy
    change spatial (v U) x = 0
    funext i j
    simp [spatial,he.fderiv_eq (𝕜 := ℝ)]
  intro x hx
  rcases gap hw ho hx with hl | hr
  · exact h {a | a 0 < -1/2} (isOpen_lt (continuous_apply 0) continuous_const) _
      (fun _ ha => left U ha) (show x 0 < -1/2 by linarith)
  · exact h {a | 1/2 < a 0} (isOpen_lt continuous_const (continuous_apply 0)) _
      (fun _ ha => right U ha) (show 1/2 < x 0 by linarith)

theorem data (U : ℝ) : Data (body water object hw ho) 0 (v U) := by
  refine ⟨?_,(flat hw ho U).trans (interior_mono ?_),?_⟩
  · exact ((contDiff_const.sub (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp
        ((contDiff_apply ℝ ℝ 0).add contDiff_const)))).mul contDiff_const).smul contDiff_const
  · intro x hx
    change spatial (v U) x = 0 at hx
    change Spectrum (spatial (v U) x) 0
    simp [hx,Spectrum,trace,jac,minorSum,Matrix.det_fin_three]
  · rw [zero_smul]
    exact (closure_minimal inter_subset_left (body water object hw ho).compact.isClosed).trans
      (flat hw ho U)

/-- The two facing labels reach the very same spatial point at time 1/U. -/
theorem impact {U : ℝ} (hU : 0 < U) :
    (coast (v U)).pos (1/U) (-e) = 0 ∧ (coast (v U)).pos (1/U) e = 0 := by
  have h : 1/U * U = 1 := div_mul_cancel₀ _ hU.ne'
  constructor
  · change -e + (1/U) • v U (-e) = 0
    rw [left U (x := -e) (by norm_num [e]),smul_smul,h,one_smul,neg_add_cancel]
  · change e + (1/U) • v U e = 0
    rw [right U (x := e) (by norm_num [e]),smul_smul,mul_neg,h,neg_smul,one_smul,add_neg_cancel]

theorem before {t U : ℝ} (ht : t * U < 1) :
    InjOn ((coast (v U)).pos t) (body water object hw ho).region := by
  have cross {x y : Vec} (hx : x 0 ≤ -1) (hy : 1 ≤ y 0) :
      (coast (v U)).pos t x ≠ (coast (v U)).pos t y := by
    intro he
    have hc := congrFun he 0
    change (x + t • v U x) 0 = (y + t • v U y) 0 at hc
    rw [left U (x := x) (by linarith),right U (x := y) (by linarith)] at hc
    simp [e] at hc
    linarith
  intro x hx y hy he
  rcases gap hw ho hx with xl | xr <;> rcases gap hw ho hy with yl | yr
  · change x + t • v U x = y + t • v U y at he
    rw [left U (x := x) (by linarith),left U (x := y) (by linarith)] at he
    exact add_right_cancel he
  · exact (cross xl yr he).elim
  · exact (cross yl xr he.symm).elim
  · change x + t • v U x = y + t • v U y at he
    rw [right U (x := x) (by linarith),right U (x := y) (by linarith)] at he
    exact add_right_cancel he

theorem separated_iff {T U : ℝ} (_hT : 0 ≤ T) (hU : 0 < U) :
    Separated (v U) (body water object hw ho) T ↔ T * U < 1 := by
  rw [Kasumi.FreeBoundary.separated_iff]
  constructor
  · intro hi
    by_contra! h
    have ht : 1/U ∈ Icc 0 T := ⟨div_nonneg zero_le_one hU.le,(div_le_iff₀ hU).mpr h⟩
    have he := hi _ ht (faces hw ho).1 (faces hw ho).2 ((impact hU).1.trans (impact hU).2.symm)
    have hn := congrFun he 0
    norm_num [e] at hn
  · exact fun h _ ht => before hw ho ((mul_le_mul_of_nonneg_right ht.2 hU.le).trans_lt h)

end Kasumi.FreeBoundary.Horizon.Boxes
end
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.norm_e
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.faces
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.nonempty
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.gap
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.left
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.right
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.speed
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.flat
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.data
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.impact
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.before
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.separated_iff
