import reaction_operator

/-! Componentwise face error implies rowwise pressure, shock heat and
dissipation intervals. A velocity interval may cross zero or include
both open and closed inlet states. -/
noncomputable section
namespace Kasumi.Reaction
open Finset Set

theorem heat_mono : Monotone heat := by
  intro x y h
  have hx := le_max_right x (0:ℝ)
  have hy := le_max_right y (0:ℝ)
  have hm := max_le_max h (le_refl (0:ℝ))
  have hb : mach (max x 0) ^ 2 ≤ mach (max y 0) ^ 2 :=
    pow_le_pow_left₀ (zero_le_one.trans (mach_one hx)) (mach_mono hx hm) 2
  rw [heat,heat,mul_div_assoc,mul_div_assoc]
  refine mul_le_mul (mul_le_mul (push_mono h) hm hx (push_nonneg _)) ?_ ?_
    (mul_nonneg (push_nonneg _) hy)
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hb]
  · apply div_nonneg _ (by positivity)
    nlinarith only [mach_one hx]

namespace Law
variable (l : Law) {w z δ : ℝ}

theorem shock_anti : Antitone l.shock := fun _ _ h =>
  mul_le_mul_of_nonneg_left (heat_mono (sub_le_sub_left h l.wind)) l.aperture

theorem load_interval (h : |w-z| ≤ δ) :
    l.load w ∈ Icc (l.load (z+δ)) (l.load (z-δ)) := by
  obtain ⟨ha,hb⟩ := abs_sub_le_iff.mp h
  exact ⟨l.load_anti (by linarith),l.load_anti (by linarith)⟩

theorem shock_interval (h : |w-z| ≤ δ) :
    l.shock w ∈ Icc (l.shock (z+δ)) (l.shock (z-δ)) := by
  obtain ⟨ha,hb⟩ := abs_sub_le_iff.mp h
  exact ⟨l.shock_anti (by linarith),l.shock_anti (by linarith)⟩

theorem visc_interval (h : |w-z| ≤ δ) :
    l.visc w ∈ Icc (l.d * (max (|z|-δ) 0)^2) (l.d * (|z|+δ)^2) := by
  have ha : max (|z|-δ) 0 ≤ |w| := by
    apply max_le _ (abs_nonneg w)
    rw [sub_le_comm]
    exact (abs_sub_abs_le_abs_sub z w).trans ((abs_sub_comm z w).le.trans h)
  have hb : |w| ≤ |z|+δ := by linarith only [abs_sub_abs_le_abs_sub w z,h]
  rw [visc,←sq_abs w]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) ha 2) l.passive,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 2) l.passive⟩

def Bracket (w z δ : ℝ) : Prop :=
  l.load w ∈ Icc (l.load (z+δ)) (l.load (z-δ)) ∧
  l.shock w ∈ Icc (l.shock (z+δ)) (l.shock (z-δ)) ∧
  l.visc w ∈ Icc (l.d * (max (|z|-δ) 0)^2) (l.d * (|z|+δ)^2)

theorem bracket (h : |w-z| ≤ δ) : l.Bracket w z δ :=
  ⟨l.load_interval h,l.shock_interval h,l.visc_interval h⟩

end Law

namespace Grid
variable {I R : Type} [Fintype I] (g : Grid I R) {w z : I → ℝ} {e : ℝ}

theorem row_error (h : ∀ i, |w i-z i| ≤ e) (j : R) :
    |g.applyB w j-g.applyB z j| ≤ (∑ i, |g.B j i|)*e := by
  rw [← difference,applyB,sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem row_bracket (h : ∀ i, |w i-z i| ≤ e) (j : R) :
    (g.law j).Bracket (g.applyB w j) (g.applyB z j) ((∑ i, |g.B j i|)*e) :=
  (g.law j).bracket (g.row_error h j)

end Grid
end Kasumi.Reaction
end

#print axioms Kasumi.Reaction.heat_mono
#print axioms Kasumi.Reaction.Law.shock_anti
#print axioms Kasumi.Reaction.Law.load_interval
#print axioms Kasumi.Reaction.Law.shock_interval
#print axioms Kasumi.Reaction.Law.visc_interval
#print axioms Kasumi.Reaction.Law.bracket
#print axioms Kasumi.Reaction.Grid.row_error
#print axioms Kasumi.Reaction.Grid.row_bracket
