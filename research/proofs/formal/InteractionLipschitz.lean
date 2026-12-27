import InteractionWindows

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open BuriedFV (lower_admits upper_admits copies copied_sum)
variable {q r : ℝ} {k m N : ℕ}
variable (s : Instant a) {v : Channels} {d : ℝ}
variable {c : Channels} {e z : ℝ}
variable {d' : ℝ}

def increasingBoth (t u x y : ℝ) := x ≤ y ∧ t-x ≤ u-y

theorem max_increasing {t u x y z w : ℝ} (hx : increasingBoth t u x y)
    (hz : increasingBoth t u z w) : increasingBoth t u (max x z) (max y w) := by
  refine ⟨max_le_max hx.1 hz.1,?_⟩
  rcases le_total y w with hy|hy
  · rw [max_eq_right hy]
    exact (sub_le_sub le_rfl (le_max_right x z)).trans hz.2
  rw [max_eq_left hy]
  exact (sub_le_sub le_rfl (le_max_left x z)).trans hx.2

theorem min_increasing {t u x y z w : ℝ} (hx : increasingBoth t u x y)
    (hz : increasingBoth t u z w) : increasingBoth t u (min x z) (min y w) := by
  refine ⟨min_le_min hx.1 hz.1,?_⟩
  rcases le_total x z with hy|hy
  · rw [min_eq_left hy]
    exact hx.2.trans (sub_le_sub le_rfl (min_le_left y w))
  rw [min_eq_right hy]
  exact hz.2.trans (sub_le_sub le_rfl (min_le_right y w))

theorem scaled_rate (hp : Admits a p) (hq : Admits a q) (h : p ≤ q) :
    rate p ≤ rate q ∧ rate q-rate p ≤ q-p := by
  obtain ⟨h₁,h₂⟩ := pair_order hp hq h
  unfold partner at h₂
  exact ⟨h₁,by linarith only [h₂]⟩

variable (h : admissibleRow a N k m d) (h' : admissibleRow a N k m d') (hd : d ≤ d')
include h h' hd
theorem low_increasing :
    increasingBoth (spreadScale s*d) (spreadScale s*d') (lowShare s N d) (lowShare s N d') := by
  have hn : 0 < (N:ℝ) := by rw [h.1]; positivity
  obtain ⟨hl,hv⟩ := scaled_rate (mean_row h) (mean_row h')
    (add_le_add le_rfl (div_le_div_of_nonneg_right hd hn.le))
  have hu := mul_le_mul_of_nonneg_left hv hn.le
  rw [add_sub_add_left_eq_sub,mul_sub (N:ℝ) (d'/_),mul_div_cancel₀ _ hn.ne',
    mul_div_cancel₀ _ hn.ne'] at hu
  refine ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hn.le) (scale_positive s).le,?_⟩
  rw [lowShare,lowShare,←mul_sub,←mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu]) (scale_positive s).le

theorem high_increasing :
    increasingBoth (spreadScale s*d) (spreadScale s*d') (highShare s k m d) (highShare s k m d') := by
  have hr : remainderP a k m d ≤ remainderP a k m d' :=
    sub_le_sub (add_le_add le_rfl hd) le_rfl
  obtain ⟨hl,hv⟩ := scaled_rate h.2 h'.2 hr
  rw [show remainderP a k m d'-remainderP a k m d = d'-d by unfold remainderP;ring] at hv
  simp only [increasingBoth,highShare,reducedTotal,←mul_sub]
  exact ⟨mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) (scale_positive s).le,
    mul_le_mul_of_nonneg_left (by linarith only [hv]) (scale_positive s).le⟩

theorem axis_increasing (c : Channels) (e : ℝ) :
    increasingBoth (spreadScale s*d) (spreadScale s*d') (axisLow s N c e d) (axisLow s N c e d') ∧
    increasingBoth (spreadScale s*d) (spreadScale s*d') (axisHigh s k m c e d) (axisHigh s k m c e d') := by
  have he := mul_le_mul_of_nonneg_left hd (scale_positive s).le
  exact ⟨max_increasing (low_increasing s h h' hd) (by constructor <;> linarith only [he]),
    min_increasing (high_increasing s h h' hd) (by constructor <;> linarith only [he])⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.max_increasing
#print axioms Kasumi.Interaction.min_increasing
#print axioms Kasumi.Interaction.scaled_rate
#print axioms Kasumi.Interaction.low_increasing
#print axioms Kasumi.Interaction.high_increasing
#print axioms Kasumi.Interaction.axis_increasing
