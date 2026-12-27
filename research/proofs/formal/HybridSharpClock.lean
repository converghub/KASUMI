import ReviewHybrid

/-! Sharp dimensionless time bound over all pressure ranges and all admissible schedules. The unique extremizing pressure band is a singleton. -/
noncomputable section
namespace Kasumi.HybridSharp
open BuriedFV PressureBox InstrumentReview

open Buried

def critical := 1 + 2*Real.sqrt 7/3
def cap := 16 / (17*(33+12*Real.sqrt 7))

theorem critical_lt : 1<critical := by
  have h := Real.sqrt_pos_of_pos (show (0:ℝ)<7 by norm_num)
  unfold critical
  linarith only [h]

theorem cap_pos : 0<cap := by unfold cap; positivity

theorem exact_window (a : Buried.Range) : 16*(3*a.lo+1)*window a = a.lo-1 := by
  have he : speed a.lo*(2*(a.lo-1)) = a.lo+3 :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) (sub_pos.mpr a.strong)).ne'
  have hh : (1+speed a.lo)*(2*(a.lo-1)) = 3*a.lo+1 := by linarith only [he]
  have hp : 0 < 32*(1+speed a.lo) := by
    have hs := high a.strong
    positivity
  rw [←hh,window]
  linear_combination (a.lo-1) * mul_div_cancel₀ (1:ℝ) hp.ne'

theorem endpoint_clock (a : Buried.Range) :
    BuriedFV.scale a (window a) = 16*(a.lo-1)/(17*((3*a.lo+1)*(3*a.hi+4))) := by
  have hlo : 0<3*a.lo+1 := by linarith only [a.strong]
  have hhi : 0<3*a.hi+4 := by linarith only [a.strong,a.valid]
  have hd : density a=(3*a.hi+4)/2 := by unfold density load Buried.guard; ring
  have he := paid a (window a)
  rw [hd,kappa] at he
  apply (eq_div_iff (show (17:ℝ)*((3*a.lo+1)*(3*a.hi+4))≠0 by positivity)).mpr
  linear_combination 34*(3*a.lo+1)*he + 16*exact_window a

theorem window_difference (a : Buried.Range) :
    (3*a.lo+1)*(3*a.hi+4)-(a.lo-1)*(33+12*Real.sqrt 7) =
    (3*(a.lo-1)-2*Real.sqrt 7)^2+(3*a.lo+1)*(3*(a.hi-a.lo)) := by
  linear_combination -4 * Real.sq_sqrt (show (0:ℝ)≤7 by norm_num)

theorem clock_max (a : Buried.Range) :
    BuriedFV.scale a (window a) ≤ cap ∧
    (BuriedFV.scale a (window a)=cap ↔ a.lo=critical ∧ a.hi=a.lo) := by
  have hlo : 0<3*a.lo+1 := by linarith only [a.strong]
  have hhi : 0<3*a.hi+4 := by linarith only [a.strong,a.valid]
  have h₁ : 0<(17:ℝ)*((3*a.lo+1)*(3*a.hi+4)) := by positivity
  have h₂ : 0<(17:ℝ)*(33+12*Real.sqrt 7) := by positivity
  rw [endpoint_clock,cap,div_le_div_iff₀ h₁ h₂,div_eq_div_iff h₁.ne' h₂.ne']
  have hs := sq_nonneg (3*(a.lo-1)-2*Real.sqrt 7)
  have hn := mul_nonneg hlo.le (mul_nonneg (show (0:ℝ)≤3 by norm_num) (sub_nonneg.mpr a.valid))
  have he := window_difference a
  refine ⟨by linarith only [he,hs,hn],?_⟩
  constructor
  · intro h
    have hz : (3*(a.lo-1)-2*Real.sqrt 7)^2=0 := by linarith only [he,h,hn,hs]
    have hw : (3*a.lo+1)*(3*(a.hi-a.lo))=0 := by linarith only [he,h,hn,hs]
    unfold critical
    exact ⟨by linarith only [sq_eq_zero_iff.mp hz],
      by linarith only [(mul_eq_zero.mp hw).resolve_left hlo.ne']⟩
  rintro ⟨hl,hh⟩
  unfold critical at hl
  rw [hh,sub_self,mul_zero,mul_zero,show 3*(a.lo-1)-2*Real.sqrt 7=0 by linarith only [hl]] at he
  rw [hh]
  linarith only [he]

variable {a : Buried.Range} {H : List ℝ}

theorem schedule_max (w : Schedule a H) :
    (increments a H).sum ≤ cap ∧
    ((increments a H).sum=cap ↔ H.sum=window a ∧ a.lo=critical ∧ a.hi=a.lo) := by
  have hm : StrictMono (BuriedFV.scale a) := by
    intro x y h
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h kappa_pos) (density_pos a)
  have ht := hm.monotone w.finish
  obtain ⟨hu,he⟩ := clock_max a
  rw [increment_sum]
  refine ⟨ht.trans hu,?_⟩
  constructor
  · intro h
    have hu' : BuriedFV.scale a (window a)=cap := le_antisymm hu (h ▸ ht)
    exact ⟨hm.injective (h.trans hu'.symm),he.mp hu'⟩
  rintro ⟨h,h'⟩
  rw [h,he.mpr h']

def peak : Buried.Range := ⟨critical,critical,critical_lt,le_rfl⟩

theorem peak_clock : BuriedFV.scale peak (window peak)=cap :=
  (clock_max peak).2.mpr ⟨rfl,rfl⟩

theorem peak_valid : Schedule peak [window peak] := by
  exact ⟨by simpa using (window_pos peak).le,by simp⟩

end Kasumi.HybridSharp
#print axioms Kasumi.HybridSharp.critical_lt
#print axioms Kasumi.HybridSharp.cap_pos
#print axioms Kasumi.HybridSharp.exact_window
#print axioms Kasumi.HybridSharp.endpoint_clock
#print axioms Kasumi.HybridSharp.window_difference
#print axioms Kasumi.HybridSharp.clock_max
#print axioms Kasumi.HybridSharp.schedule_max
#print axioms Kasumi.HybridSharp.peak_clock
#print axioms Kasumi.HybridSharp.peak_valid
