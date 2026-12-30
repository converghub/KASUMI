import ImpactGridBoxClassification
import ImpactGridBoxCompare

/-!
Restricting the real problem to admissible rational measurement times
does not improve the sharp coefficient. Arbitrarily short rational clocks
with a single time panel suffice to rule out any larger value.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

noncomputable def sweepFloor (j : ℕ) : ℝ := if j = 1 then -(1/2) else 1/2

theorem small_upper {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (j : ℕ) :
    net h 1 j ≤ (sweepFloor j+5*h)*h/(1+h)^2 := by
  have hs : h^2 ≤ h := by simpa only [sq] using mul_le_of_le_one_right hh.le hu
  rw [sweepFloor]
  split
  · rename_i hj
    subst j
    refine (single_upper hh).trans ?_
    have ht : h^3 ≤ h := by
      rw [pow_succ]
      exact (mul_le_of_le_one_right (sq_nonneg h) hu).trans hs
    have hm : -1+2*h+4*h^2+2*h^3 ≤ (-(1/2)+5*h)*2*(1+h) := by
      linarith only [hh,ht,sq_nonneg h]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ h*(1+h)^2 by positivity)]
  refine (implicit_envelope hh j).trans ?_
  have hm : (1+2*h)*(1+h) ≤ (1/2+5*h)*2 := by linarith only [hh,hs]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ h*(1+h) by positivity)]

theorem clock_below {x : ℝ} (hx : 0 < x) :
    ∃ t : ℚ, 0 < t ∧ t ≤ 100 ∧ (t:ℝ) ≤ 1 ∧ (t:ℝ) < x := by
  obtain ⟨t,ht,hu⟩ := exists_rat_btwn (lt_min zero_lt_one hx)
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hu
  refine ⟨t,Rat.cast_pos.mp ht,?_,ha.le,hb⟩
  exact_mod_cast (ha.le.trans (by norm_num : (1:ℝ) ≤ 100))

theorem rational_frozen (B : ℝ) :
    ∃ t : ℚ, 0 < t ∧ t ≤ 100 ∧ net t 1 0 < B*t/(1+(t:ℝ))^2 := by
  obtain ⟨t,ht,hu,_,hs⟩ := clock_below (by positivity : 0 < 1/(|B|+2))
  have ha : (0:ℝ) < t := Rat.cast_pos.mpr ht
  rw [lt_div_iff₀ (by positivity)] at hs
  have h₁ : -(|B| * (t:ℝ)) ≤ B*t/(1+(t:ℝ))^2 := by
    rw [le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right (neg_abs_le B) ha.le
    have hn := le_mul_of_one_le_right (mul_nonneg (abs_nonneg B) ha.le)
      (one_le_pow₀ (le_add_of_nonneg_right ha.le) (n:=2))
    linarith only [hm,hn]
  refine ⟨t,ht,hu,lt_of_lt_of_le ?_ h₁⟩
  rw [zero_sweep ha]
  linarith only [ha,hs,rectangle ha]

theorem sharp_mesh (j : ℕ) (B : ℝ) :
    (∀ t : ℚ, 0 < t → t ≤ 100 → ∀ d : Grid, d.j = j →
      let h := meshStep t d.n
      B*h/(1+h)^2 ≤ net h d.n d.j) ↔ 0 < j ∧ B ≤ sweepFloor j := by
  constructor
  · intro H
    have h₁ (t : ℚ) (ht : 0 < t) (hu : t ≤ 100) :
        B*t/(1+(t:ℝ))^2 ≤ net t 1 j := by
      simpa only [meshStep,Nat.cast_one,div_one] using
        H t ht hu ⟨1,1,j,Nat.one_pos,Nat.one_pos⟩ rfl
    constructor
    · by_contra! hj
      have he : j = 0 := by omega
      subst j
      obtain ⟨t,ht,hu,hs⟩ := rational_frozen B
      exact not_le_of_gt hs (h₁ t ht hu)
    by_contra! hb
    obtain ⟨t,ht,hu,hs,ha⟩ := clock_below
      (div_pos (sub_pos.mpr hb) (by norm_num : (0:ℝ) < 5))
    have hv : (0:ℝ) < t := Rat.cast_pos.mpr ht
    have hn := (h₁ t ht hu).trans (small_upper hv hs j)
    rw [div_le_div_iff_of_pos_right (by positivity),mul_le_mul_iff_of_pos_right hv] at hn
    linarith only [hn,ha]
  intro hb t ht _ d hd
  subst j
  exact (sharp_sweeps d.j B).mpr hb _ (cast_pos ht d) _ d.steps

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.small_upper
#print axioms Kasumi.Impact.Port.GridBox.clock_below
#print axioms Kasumi.Impact.Port.GridBox.rational_frozen
#print axioms Kasumi.Impact.Port.GridBox.sharp_mesh
