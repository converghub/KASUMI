import ImpactDesignCut

/-! The observation schedule uses only one cell, two one-step trials, and a separate replay. Its parameters depend on the duration alone. -/
noncomputable section
namespace Kasumi.Impact.Port.Design
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Atlas.Cylinder (meshStep)
variable {T h b c z u v p r t : ℝ} {m n j k : ℕ} {x y : Heat}

def largeCount (T : ℝ) := max 8 ⌈2*T⌉₊
def count (T : ℝ) := if T ≤ 7/4 then 64 else largeCount T
def last (T : ℝ) : ℕ := if T ≤ 7/4 then 2 else 0

theorem count_pos (T : ℝ) : 0 < count T := by
  unfold count largeCount
  split <;> omega

theorem short (hT : 0 < T) (ht : T ≤ 7/4) :
    Stable (net T 1 (sweeps T)) (cut T) (net (meshStep T 64) 64 2) (U 64) (V 64) := by
  have hh : 0 < meshStep T 64 := div_pos hT (by norm_num)
  have hm : 0 < net (meshStep T 64) 64 2 := two_suffice hh (by decide) le_rfl
  have hs : net (meshStep T 64) 64 2 ≤ 7/256 := by
    have hx := (speed_bounds hh (by decide : 0 < 64)).2.trans_le (min_le_left _ _)
    have he := (damping_bounds hh (by decide : 0 < 64) 2).2
    unfold net meshStep at *
    norm_num at *
    linarith only [ht,hx,he]
  have hp := two_suffice hT Nat.one_pos (sweep_min hT)
  have ha := spread_any hT
  refine ⟨hp.le,(cut_interval hT).1.le,ha,by norm_num [U],by norm_num [V],normalize _,?_,?_,?_⟩
  · norm_num [U,V]
    linarith only [hp,hm]
  · norm_num [U,V]
    linarith only [cut_small hT ht,hs]
  have hf : 2*|net (meshStep T 64) 64 2|/(net T 1 (sweeps T)+cut T) ≤ 7/32 := by
    rw [abs_of_pos hm,div_le_iff₀ (by linarith only [ha])]
    linarith only [hs,ha]
  norm_num [U,V]
  linarith only [hf]

theorem large_step (hT : 0 < T) (ht : 7/4 ≤ T) :
    7/32 ≤ meshStep T (largeCount T) ∧ meshStep T (largeCount T) ≤ 1/2 := by
  have h8 : 8 ≤ largeCount T := le_max_left _ _
  have hn : 0 < (largeCount T:ℝ) := by exact_mod_cast (show 0 < largeCount T by omega)
  rw [meshStep,le_div_iff₀ hn,div_le_iff₀ hn]
  have he : (largeCount T:ℝ) ≤ 4*T+1 := by
    rw [largeCount,Nat.cast_max,max_le_iff]
    norm_num
    exact ⟨by linarith,(Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*T)).le.trans
      (by linarith)⟩
  have hj : 2*T ≤ (largeCount T:ℝ) := (Nat.le_ceil (2*T)).trans
    (Nat.cast_le.mpr (le_max_right _ _))
  constructor <;> linarith only [he,hj,ht]

theorem long (hT : 0 < T) (ht : 7/4 ≤ T) :
    Stable (net T 1 (sweeps T)) (cut T) (net (meshStep T (largeCount T)) (largeCount T) 0)
      (U (largeCount T)) (V (largeCount T)) := by
  let n := largeCount T
  obtain ⟨hl,hu,hv,hw,hg⟩ := step_coeffs (show 8 ≤ n from le_max_left _ _)
  obtain ⟨h₁,h₂⟩ := large_step hT ht
  have hs : 0 < meshStep T n := lt_of_lt_of_le (by norm_num) h₁
  have hd : 1/2 ≤ cut (meshStep T n) := by linarith only [rectangle hs,h₂]
  have hf : cut (meshStep T n) ≤ 32/39 := by
    apply (cut_high hs).trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [h₁]
  have hc : cut T ≤ 4/11 := by
    apply (cut_high hT).trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht]
  have ha := spread_large hT ht
  have hb : 2/5 ≤ net T 1 (sweeps T) := by linarith only [ha,hc]
  have hp := (cut_interval hT).1.le
  rw [zero_sweep hs]
  refine ⟨le_trans (by norm_num) hb,hp,spread_any hT,lt_of_lt_of_le (by norm_num) hl,
    hv.le,normalize _,?_,?_,?_⟩
  · linarith only [hl,hf,mul_le_mul hg hb (by norm_num) (by linarith only [hg])]
  · linarith only [hu,hd,mul_nonneg (show 0 ≤ 14*(U n-V n) by linarith only [hg]) hp]
  have hq : 2*|-cut (meshStep T n)|/(net T 1 (sweeps T)+cut T) ≤ 31/16 := by
    rw [abs_neg,abs_of_pos (cut_interval hs).1,div_le_iff₀ (by linarith only [ha])]
    linarith only [ha,hf]
  linarith only [hl,hw,hq]

theorem schedule (hT : 0 < T) :
    Stable (net T 1 (sweeps T)) (cut T) (net (meshStep T (count T)) (count T) (last T))
      (U (count T)) (V (count T)) := by
  by_cases ht : T ≤ 7/4
  · simpa only [count,last,if_pos ht] using short hT ht
  simpa only [count,last,if_neg ht] using long hT (not_le.mp ht).le

end Kasumi.Impact.Port.Design
#print axioms Kasumi.Impact.Port.Design.count_pos
#print axioms Kasumi.Impact.Port.Design.short
#print axioms Kasumi.Impact.Port.Design.large_step
#print axioms Kasumi.Impact.Port.Design.long
#print axioms Kasumi.Impact.Port.Design.schedule
