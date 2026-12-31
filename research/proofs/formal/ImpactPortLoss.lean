import ImpactPortIteration

/-! Exact attenuation and a first-order step bound versus a j-th-order iteration bound. Even the zero-sweep history is covered. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

def unfinished (u h : ℝ) (n j : ℕ) := (be u h n)^2 - (approx u h j n)^2
def damping (h : ℝ) (n j : ℕ) := unfinished 1 h n j / release 1 (grid 0 h n)

theorem unit_unfinished (u h : ℝ) (n j : ℕ) :
    unfinished u h n j = u^2 * unfinished 1 h n j := by
  unfold unfinished approx Relax.be Relax.stopped
  ring

theorem incomplete (hu : 0 < u) (hh : 0 < h) (hn : 0 < n) (j : ℕ) :
    unfinished u h n j < 0 := by
  apply sub_neg.mpr
  exact pow_lt_pow_left₀ (Relax.stopped_lag hu hh (eps_bounds hh j).1 hn)
    (Relax.be_pos hu hh n).le (by decide)

theorem damping_bounds (hh : 0 < h) (hn : 0 < n) (j : ℕ) :
    -(eps h j) < damping h n j ∧ damping h n j < 0 := by
  have hD := release_pos (u:=1) zero_lt_one (elapsed hh hn)
  refine ⟨(lt_div_iff₀ hD).mpr ?_,div_neg_of_neg_of_pos (incomplete zero_lt_one hh hn j) hD⟩
  unfold unfinished
  linarith only [relative 1 hh j n,mul_lt_mul_of_pos_left (lag_strict zero_lt_one hh hn)
    (eps_bounds hh j).1]

theorem damping_eq (u : ℝ) (hh : 0 < h) (hn : 0 < n) (j : ℕ) :
    damping h n j * release u (grid 0 h n) = unfinished u h n j := by
  have hd := release_pos (u:=1) zero_lt_one (elapsed hh hn)
  rw [unit_release u,unit_unfinished u,damping]
  field_simp
  ring

theorem residual_negative (R : ℝ → ℝ) (B : ℝ) (hu : 0 < u) (hh : 0 < h)
    (hn : 0 < n) (j : ℕ) :
    defect (operator R) (grid 0 h) (track R h u B (approx u h j)) n < 0 := by
  rw [defect_eq]
  refine Finset.sum_neg (fun i _ => ?_) ⟨0,Finset.mem_range.mpr hn⟩
  rw [step_residual _ hh]
  obtain ⟨he,hb,_⟩ := eps_bounds hh j
  have hp (l : ℕ) : 0 < approx u h j l := (Relax.stopped_bounds hu hh he.le hb l).1
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (hp _))
    (mul_pos (mul_pos he hh) (hp i))

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.unit_unfinished
#print axioms Kasumi.Impact.Port.incomplete
#print axioms Kasumi.Impact.Port.damping_bounds
#print axioms Kasumi.Impact.Port.damping_eq
#print axioms Kasumi.Impact.Port.residual_negative
