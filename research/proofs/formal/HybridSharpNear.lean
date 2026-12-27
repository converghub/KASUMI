import HybridSharpClock

/-! Explicit nondegenerate rational pressure bands reaching within any prescribed positive tolerance of the sharp physical clock. -/
noncomputable section
namespace Kasumi.HybridSharp
open BuriedFV PressureBox InstrumentReview

variable {ε : ℝ}

theorem cap_small : cap < 1/68 := by
  have h := pressure_clock peak_valid
  simpa only [increment_sum,List.sum_cons,List.sum_nil,add_zero,peak_clock] using h

theorem separation (a : Buried.Range) (hε : 0<ε) (hu : ε≤1) (hl : critical≤a.lo)
    (hh : a.hi < critical+ε) :
    (3*a.lo+1)*(3*a.hi+4)-(a.lo-1)*(33+12*Real.sqrt 7) <
      ε*((3*a.lo+1)*(3*a.hi+4)) := by
  have hp : 0<3*a.lo+1 := by linarith only [a.strong]
  have hgap : a.hi-a.lo<ε := by linarith only [hl,hh]
  have h₁ : (3*(a.lo-1)-2*Real.sqrt 7)^2 ≤ 9*ε := by
    have h₀ := pow_le_pow_left₀ (sub_nonneg.mpr hl)
      (show a.lo-critical≤ε by linarith only [a.valid,hh]) 2
    unfold critical at h₀
    linarith only [h₀,mul_le_mul_of_nonneg_left hu hε.le]
  have h₂ : (3*a.lo+1)*(3*(a.hi-a.lo)) < (3*a.lo+1)*(3*ε) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hgap (by norm_num)) hp
  have h₃ : 9 < 4*(3*a.lo+1) := by linarith only [a.strong]
  have h₄ : 7<3*a.hi+4 := by linarith only [a.strong,a.valid]
  rw [window_difference]
  linarith only [h₁,h₂,mul_lt_mul_of_pos_left h₃ hε,
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h₄ hp) hε]

theorem near_clock (a : Buried.Range) (hε : 0<ε) (hu : ε≤1) (hl : critical≤a.lo)
    (hh : a.hi < critical+ε) :
    cap-ε < BuriedFV.scale a (Buried.window a) := by
  have hp : 0<3*a.lo+1 := by linarith only [a.strong]
  have hq : 0<3*a.hi+4 := by linarith only [a.strong,a.valid]
  have hd := mul_pos hp hq
  have h₁ := mul_lt_mul_of_pos_left (separation a hε hu hl hh) cap_pos
  have h₂ := mul_lt_mul_of_pos_right (show cap<1 by linarith only [cap_small]) (mul_pos hε hd)
  have h₃ : cap*(17*(33+12*Real.sqrt 7))=16 :=
    div_mul_cancel₀ _ (by positivity)
  have h₄ := (eq_div_iff (mul_pos (by norm_num : (0:ℝ)<17) hd).ne').mp (endpoint_clock a)
  apply lt_of_mul_lt_mul_right _ hd.le
  linarith only [h₁,h₂,congrArg (fun x => x*(a.lo-1)) h₃,h₄]

def gauge (l v : ℚ) : QInput := ⟨l,v,[qWindow ⟨l,v,[],1⟩],1⟩

theorem gauge_window (l v : ℚ) : (gauge l v).steps.sum=qWindow (gauge l v) := by
  rw [gauge,List.sum_cons,List.sum_nil,add_zero]
  rfl

theorem gauge_member (l v : ℚ) : (gauge l v).steps.sum∈(gauge l v).steps := by
  rw [gauge_window]
  exact List.mem_cons_self

theorem gauge_positive {l v : ℚ} (hl : 1<l) : 0<(gauge l v).steps.sum := by
  rw [gauge_window]
  change 0 < (1:ℚ)/(32*(1+(l+3)/(2*(l-1))))
  have hp : 0<l := zero_lt_one.trans hl
  have ht : 0<l-1 := sub_pos.mpr hl
  positivity

theorem gauge_valid {l v : ℚ} (hl : 1<l) (hv : l≤v) : validInput (gauge l v)=true := by
  simp only [validInput,decide_eq_true_eq]
  refine ⟨hl,hv,by exact Nat.zero_lt_one,?_,(gauge_window l v).le⟩
  intro x hx
  have e : x=qWindow (gauge l v) := List.mem_singleton.mp hx
  rw [e,←gauge_window]
  exact (gauge_positive hl).le

theorem gauge_limit (hε : 0<ε) (hu : ε≤1) :
    ∃ l v : ℚ, 1<l ∧ l<v ∧ ∃ hv : validInput (gauge l v)=true,
      cap-ε < (increments (asRange (gauge l v) hv) (qSteps (gauge l v))).sum := by
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (show critical<critical+ε by linarith only [hε])
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn hl'
  have hl₀ : 1<l := by exact_mod_cast critical_lt.trans hl
  have hv₀ : l<v := by exact_mod_cast hv
  have h := gauge_valid hl₀ hv₀.le
  refine ⟨l,v,hl₀,hv₀,h,?_⟩
  rw [increment_sum,←qSteps_sum,gauge_window,qWindow_cast _ h]
  exact near_clock _ hε hu hl.le hv'

end Kasumi.HybridSharp
#print axioms Kasumi.HybridSharp.cap_small
#print axioms Kasumi.HybridSharp.separation
#print axioms Kasumi.HybridSharp.near_clock
#print axioms Kasumi.HybridSharp.gauge_window
#print axioms Kasumi.HybridSharp.gauge_member
#print axioms Kasumi.HybridSharp.gauge_positive
#print axioms Kasumi.HybridSharp.gauge_valid
#print axioms Kasumi.HybridSharp.gauge_limit
