import medium_fb_growth
import medium_fb_smooth

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set Filter Driven
open scoped Topology NNReal

variable {n : ℕ} (S : Model n) {z : Phase n} {x : ℝ → Phase n} {t : ℝ}

def speedCap (B : ℝ) (i : Fin (n+1)) :=
  if i = Fin.last n then speedFactor S * B else Real.sqrt (4*B^2 / S.m i)

/-- Closed inequalities, independent of the unknown terminal state.
In particular no reciprocal is evaluated at a limiting cell width. -/
def trap (u : Phase n) (T B : ℝ) : Set (Phase n) :=
  Icc ((0,0,-speedCap S B,K u) : Phase n)
    (T,fun _ => 2*B,speedCap S B,fun _ => B^2) ∩
    {y | ∀ i, K u i ≤ B * V y i}

variable {u : Phase n} {B T : ℝ}

theorem compact_trap : IsCompact (trap S u T B) := by
  apply isCompact_Icc.inter_right
  simp only [setOf_forall]
  exact isClosed_iInter (fun i =>
    isClosed_le continuous_const (continuous_const.mul (smooth_v i).continuous))

theorem trap_safe (hu : u ∈ admissible n) (hB : 0 < B) :
    trap S u T B ⊆ admissible n := by
  intro y hy i
  have hk := (hu i).2
  exact ⟨pos_of_mul_pos_right (hk.trans_le (hy.2 i)) hB.le,
    hk.trans_le (hy.1.1.2.2.2 i)⟩

theorem states (hz : z ∈ admissible n) (he : size S z ≤ B) (i : Fin (n+1)) :
    Q z i ≤ 2*B ∧ |H z i| ≤ speedCap S B i ∧ K z i ≤ B * V z i ∧ K z i ≤ B^2 := by
  have hB := (size_pos S hz).trans_le he
  have hr := (jump_bounds (jumps hz) i)
  have hq : Q z i ≤ q z := hr.2
  have hq0 : 0 < q z := q_pos hz _
  have hl := S.good.hL
  have hw : energy S z ≤ B := (le_add_of_nonneg_right
    (show 0 ≤ (q z + 2*S.d.L)/2 by positivity)).trans he
  have h2 : Q z i ≤ 2*B := by
    unfold size at he
    linarith only [hq,hl,he,(lower S hz).1]
  obtain ⟨hu,hk⟩ := (lower S hz).2.2 i
  have h3 := (div_le_iff₀ (hz i).1).mp (hu.trans hw)
  have h4 : V z i ≤ B := by unfold V; linarith only [hr.1,h2]
  refine ⟨h2,?_,h3,h3.trans ?_⟩
  · unfold speedCap
    split_ifs with e
    · subst i
      exact (wall_speed S hz).trans (mul_le_mul_of_nonneg_left he (speed_pos S).le)
    have hp := q_pos hz i
    have h5 := (div_le_iff₀ (show 0 < 2*Q z i by positivity)).mp (hk.trans hw)
    apply Real.le_sqrt (abs_nonneg _) (div_nonneg (by positivity) (S.interior i e).le) |>.mpr
    rw [sq_abs,le_div_iff₀ (S.interior i e)]
    nlinarith only [h5,mul_le_mul_of_nonneg_left h2 hB.le]
  · rw [pow_two]
    exact mul_le_mul_of_nonneg_left h4 hB.le

theorem trapped (ht : z.1 ∈ Icc 0 T) (hz : z ∈ admissible n) (he : size S z ≤ B)
    (hk : ∀ i, K u i ≤ K z i) : z ∈ trap S u T B := by
  have hh (i) := states S hz he i
  exact ⟨⟨⟨ht.1,fun i => (q_pos hz i).le,
      fun i => (abs_le.mp (hh i).2.1).1,hk⟩,
    ht.2,fun i => (hh i).1,fun i => (abs_le.mp (hh i).2.1).2,fun i => (hh i).2.2.2⟩,
    fun i => (hk i).trans (hh i).2.2.1⟩

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.compact_trap
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.trap_safe
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.states
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.trapped
