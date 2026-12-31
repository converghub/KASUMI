import ImpactGridBoxOriginClock

/-!
All nondegenerate comparator factors miss every algebraic endpoint.
The exact zero for a frozen gain is the sole exception.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

variable {h : ℚ} {n : ℕ}

theorem rational_implicit (hh : 0 < h) (hn : 0 < n) :
    ∃ q : ℚ, exactGain h n * (1-P h^n) = (q:ℝ) := by
  have ht : (0:ℝ) < h := Rat.cast_pos.mpr hh
  refine ⟨1-implicitBase h^(2*n),?_⟩
  rw [exactGain,speed,sub_add_cancel,sample_release,div_mul_cancel₀ _
    (normalization_pos ht hn).ne',resolved,one_pow,be_square,Rat.cast_sub,Rat.cast_one,
    Rat.cast_pow,cast_implicit]

theorem rational_stopped (hh : 0 < h) (hn : 0 < n) (j : ℕ) :
    ∃ q : ℚ, gain h n j * (1-P h^n) = (q:ℝ) := by
  have ht : (0:ℝ) < h := Rat.cast_pos.mpr hh
  refine ⟨1-((implicitBase h+retained h^(j+1))^2)^n,?_⟩
  rw [gain,Port.ratio,div_mul_cancel₀ _ (normalization_pos ht hn).ne',
    Q,fractional ht]
  simp only [Rat.cast_sub,Rat.cast_one,Rat.cast_pow,Rat.cast_add,cast_implicit,cast_retained]

structure Separated (h : ℝ) (n j : ℕ) : Prop where
  cut : Transcendental ℚ (Port.cut h)
  exact : Transcendental ℚ (exactGain h n)
  gain : 0 < j → Transcendental ℚ (Port.gain h n j)
  frozen : j = 0 → Port.gain h n j = 0
  speed : Transcendental ℚ (Port.speed h n)
  damping : Transcendental ℚ (Port.damping h n j)
  net : Transcendental ℚ (Port.net h n j)

theorem separated (hh : 0 < h) (hn : 0 < n) (j : ℕ) : Separated h n j := by
  have ht : (0:ℝ) < h := Rat.cast_pos.mpr hh
  obtain ⟨q,hq⟩ := rational_implicit hh hn
  obtain ⟨r,hr⟩ := rational_stopped hh hn j
  have hz := decay_transcendental hh
  have hm := normalization_pos ht hn
  have he : 0 < exactGain h n := add_pos (speed_pos ht hn) (cut_interval ht).1
  have ha : exactGain h n < 1 := speed_cut ht hn
  have hd := (damping_bounds ht hn j).2
  have hb : gain h n j < 1 := by rw [gain_split]; linarith only [ha,hd]
  refine ⟨cut_transcendental hh,ratio_test hz hn (mul_pos he hm).ne' hq,
    fun hj => ratio_test hz hn (mul_pos (gain_pos ht hn hj) hm).ne' hr,?_,?_,?_,?_⟩
  · intro hj
    have hl := zero_sweep ht n
    rw [net_eq] at hl
    rw [hj,gain]
    linarith only [hl]
  · simpa only [exactGain,add_sub_cancel_right] using difference_transcendental hh hn ha hq
  · refine ratio_test hz hn (mul_neg_of_neg_of_pos hd hm).ne (q:=r-q) ?_
    rw [Rat.cast_sub,←hr,←hq,gain_split,add_mul,add_sub_cancel_left]
  rw [net_eq]
  exact difference_transcendental hh hn hb hr

theorem mesh_separated (ht : 0 < T) (d : Grid) : Separated (meshStep T d.n) d.n d.j := by
  rw [←cast_step]
  exact separated (step_pos ht d) d.steps d.j

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.rational_implicit
#print axioms Kasumi.Impact.Port.GridBox.rational_stopped
#print axioms Kasumi.Impact.Port.GridBox.separated
#print axioms Kasumi.Impact.Port.GridBox.mesh_separated
