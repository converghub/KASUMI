import MomentThreshold

/-! Monotonicity in the sensor threshold follows from the orientation of the difference between two threshold probes. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {s t : ℝ}

theorem minus_chain (hd : Smooth a N D) (he : Smooth a N E) :
    Smooth a N (join D E 1 (-1)) := by
  constructor
  · intro i hi
    exact (continuousOn_const.mul (hd.cont i hi)).add (continuousOn_const.mul (he.cont i hi))
  intro i hi x hx
  have hu := ((hd.der i hi _ hx).const_mul (1:ℝ)).add ((he.der i hi _ hx).const_mul (-1:ℝ))
  unfold join
  convert hu using 1
  ring

theorem anti_read (ha : a.lo<a.hi) (hn : 2≤N) (hs : Smooth a N D)
    (hg : AntitoneOn (D (N-1)) (Icc a.lo a.hi)) (hp : Pair N S T) (he : inverse T ≤ inverse S) :
    0 ≤ diff D S T := by
  have hu := same_diff hs hn (b:=a) le_rfl le_rfl S T
  rw [←hu]
  apply neg_nonpos.mp
  apply drop_eps (v:=diff pole S T)
  intro e hε
  have h₁ : Chain a N (extend a D N) := fun _ hi z _ => global hs hi z
  have h₂ : StrictAntiOn (join (extend a D N) pole 1 e (N-1)) (Ioo a.lo a.hi) := by
    intro x hx y hy hxy
    simp only [join,top_ext,one_mul]
    exact add_lt_add_of_le_of_lt (hg (on_edge _ _) (on_edge _ _) (edge_mono _ hxy.le))
      (mul_lt_mul_of_pos_left (pole_anti _ _ hx hy hxy) hε)
  have hv := (comparison ha hn (join_chain h₁ (pole_chain a N) 1 e) h₂ hp he).1
  rw [join_diff] at hv
  linarith only [hv]

theorem max_antitone (h : s≤t) :
    Antitone (fun x => max (t-x) 0-max (s-x) 0) := by
  intro x y hxy
  dsimp only
  by_cases hu : y≤s
  · rw [max_eq_left (sub_nonneg.mpr (hu.trans h)),max_eq_left (sub_nonneg.mpr hu),
        max_eq_left (sub_nonneg.mpr ((hxy.trans hu).trans h)),max_eq_left (sub_nonneg.mpr (hxy.trans hu))]
    linarith
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hu))]
  rcases le_total s x with h₁|h₁
  · rw [max_eq_right (sub_nonpos.mpr h₁),sub_zero,sub_zero]
    exact max_le_max (sub_le_sub_left hxy t) le_rfl
  rw [max_eq_left (sub_nonneg.mpr (h₁.trans h)),max_eq_left (sub_nonneg.mpr h₁),sub_zero]
  exact max_le (by linarith) (by linarith)

theorem trunc_mono (ha : a.lo<a.hi) (hn : 2≤N) (hp : Pair N S T) (he : inverse T ≤ inverse S) :
    Monotone (truncated S T N) := by
  intro s t hst
  have hv : AntitoneOn (join (threshold t N) (threshold s N) 1 (-1) (N-1)) (Icc a.lo a.hi) := by
    intro x _ y _ hxy
    have hh := mul_le_mul_of_nonneg_left (max_antitone hst hxy) (show 0≤(N:ℝ) by positivity)
    dsimp only at hh
    simp only [join,threshold_top _ (show 0<N by omega)]
    linarith only [hh]
  have hh := anti_read ha hn (minus_chain (threshold_smooth a t N) (threshold_smooth a s N))
    hv hp he
  rw [join_diff,threshold_diff,threshold_diff] at hh
  linarith only [hh]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.minus_chain
#print axioms Kasumi.Buried.Moment.anti_read
#print axioms Kasumi.Buried.Moment.max_antitone
#print axioms Kasumi.Buried.Moment.trunc_mono
