import ImpactGridBoxErrorGain

/-!
The same rational budget covers all six factors and, with an additional factor |U|,
the forward increment. This covers arbitrarily many sweeps, layers and time panels.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def gridScale (T : ℚ) (d : Grid) := fractionScale T d + amplification (step T d)

theorem gridScale_pos (ht : 0 < T) (d : Grid) : 0 < gridScale T d :=
  add_pos (fraction_pos ht d) (amplification_pos (step_pos ht d))

structure Uniform (δ : ℚ) (s : Factors) : Prop where
  cut : width s.cut ≤ δ
  exact : width s.exact ≤ δ
  gain : width s.gain ≤ δ
  speed : width s.speed ≤ δ
  damping : width s.damping ≤ δ
  net : width s.net ≤ δ

theorem uniform_mono {δ ε : ℚ} {s : Factors} (h : Uniform δ s) (he : δ ≤ ε) : Uniform ε s :=
  ⟨h.cut.trans he,h.exact.trans he,h.gain.trans he,h.speed.trans he,
    h.damping.trans he,h.net.trans he⟩

theorem factor_control (hp : 32 ≤ p) (ht : 0 < T) (hu : T ≤ 100) (d : Grid) :
    Uniform (gridScale T d * roundoff p) (weights p T d ht) := by
  have hf := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (a:=fractionScale T d) (amplification_pos (step_pos ht d)).le)
    (roundoff_pos p).le
  have hc := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (a:=amplification (step T d)) (fraction_pos ht d).le)
    (roundoff_pos p).le
  have h₁ := cut_control hp ht hu d
  have h₂ := exact_control hp ht hu d
  have h₃ := gain_control hp ht hu d
  refine ⟨h₁.trans hc,h₂.trans hf,h₃.trans hf,?_,(damping_control hp ht hu d).trans hf,?_⟩
  · simp only [weights,timeFactor,gridScale,add_mul]
    refine le_trans (narrow _ _ _) ?_
    rw [width_sub]
    exact add_le_add h₂ h₁
  have he : width (sub (finiteGain p T d) (gridCut p T d ht)) ≤ gridScale T d * roundoff p := by
    rw [width_sub,gridScale,add_mul]
    exact add_le_add h₃ h₁
  simp only [weights,netFactor]
  split
  · exact (sub_le_sub le_rfl (le_max_right _ _)).trans he
  exact he

theorem signal_control (hp : 32 ≤ p) (ht : 0 < T) (hu : T ≤ 100)
    (d : Grid) (U C ν k : ℚ) :
    width (total p T U C ν k d ht) ≤ |U| * (gridScale T d * roundoff p) := by
  have hh := ordered (sub_holds (stoppedLoss_holds p ht d)
    (mul_holds (gridCut_holds p ht hu d) (released_holds p ht hu)))
  rw [total,width_sub,point_width,add_zero,point_mul_width U _ hh,width_sub]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have ha := ordered (gridCut_holds p ht hu d)
  obtain ⟨hr,hb,hv⟩ := release_witness p ht hu
  have hl := (unit_mul_width (gridCut_positive p ht hu d).le hr.le (gridCut_max p ht d) hb ha hv).trans
    (add_le_add (cut_control hp ht hu d) (release_control hp ht hu))
  refine (add_le_add (stopped_control p ht d) hl).trans ?_
  unfold gridScale
  linarith only [mul_le_mul_of_nonneg_right (fraction_dom ht d) (roundoff_pos p).le]

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.gridScale_pos
#print axioms Kasumi.Impact.Port.GridBox.uniform_mono
#print axioms Kasumi.Impact.Port.GridBox.factor_control
#print axioms Kasumi.Impact.Port.GridBox.signal_control
