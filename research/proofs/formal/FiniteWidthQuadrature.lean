import FiniteWidthIntegral

/-! Convexity bounds on an increment, derived by subtracting the primitive of an affine function before invoking the mean value theorem. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

theorem mean (p : ℝ[X]) (h : x<y) :
    ∃ z∈Ioo x y, p.eval y-p.eval x=(y-x)*(derivative p).eval z := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ h p.continuousOn
    (fun v _ => p.hasDerivAt v)
  exact ⟨z,hz,by rw [he,mul_div_cancel₀ _ (sub_pos.mpr h).ne']⟩

def slopeSubtract (p : ℝ[X]) (A B : ℝ) := p-C A*X-C (B/2)*X^2

theorem slopeRemove (p : ℝ[X]) (A B z : ℝ) :
    (derivative (slopeSubtract p A B)).eval z=(derivative p).eval z-A-B*z := by
  rw [slopeSubtract,derivative_sub,derivative_sub,derivative_C_mul_X,
    derivative_C_mul_X_pow,eval_sub,eval_sub,eval_mul,eval_pow,eval_C,eval_C,eval_X]
  norm_num

theorem affine_mean (p : ℝ[X]) (h : x<y) (A B : ℝ) :
    ∃ z∈Ioo x y, p.eval y-p.eval x - (y-x)*(A+B*(x+y)/2)=
      (y-x)*((derivative p).eval z-A-B*z) := by
  obtain ⟨z,hz,he⟩ := mean (slopeSubtract p A B) h
  rw [slopeRemove,slopeSubtract] at he
  simp only [eval_sub,eval_mul,eval_C,eval_X,eval_pow] at he
  exact ⟨z,hz,by linarith only [he]⟩

def bends (p : ℝ[X]) :=
  ∀ x y, 0≤x → x≤y → y≤1 → (derivative p).eval x≤(derivative p).eval y

def bendsMore (p : ℝ[X]) :=
  ∀ x y, 0≤x → x<y → y≤1 → (derivative p).eval x<(derivative p).eval y

theorem chords (hx : x∈Ioo (0:ℝ) 1) (p : ℝ[X]) :
    ∃ a b, 0<a ∧ a<b ∧ b<1 ∧
    p.eval x-p.eval 0 = x*(derivative p).eval a ∧
    p.eval 1-p.eval x = (1-x)*(derivative p).eval b := by
  obtain ⟨a,ha,he⟩ := mean p hx.1
  obtain ⟨b,hb,hf⟩ := mean p hx.2
  rw [sub_zero] at he
  exact ⟨a,b,ha.1,ha.2.trans hb.1,hb.2,he,hf⟩

theorem chord_below (h : bends p) (hx : x∈Ioo (0:ℝ) 1) :
    p.eval x-p.eval 0-(p.eval 1-p.eval 0)*x≤0 := by
  obtain ⟨a,b,ha,hab,hb,he,hf⟩ := chords hx p
  have ht := mul_le_mul_of_nonneg_left (h a b ha.le hab.le hb.le)
    (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le))
  linarith only [ht,he,hf,congrArg (x*·) he,congrArg (x*·) hf]

theorem chord_strict (h : bendsMore p) (hx : x∈Ioo (0:ℝ) 1) :
    p.eval x-p.eval 0-(p.eval 1-p.eval 0)*x<0 := by
  obtain ⟨a,b,ha,hab,hb,he,hf⟩ := chords hx p
  have ht := mul_lt_mul_of_pos_left (h a b ha.le hab hb.le)
    (mul_pos hx.1 (sub_pos.mpr hx.2))
  linarith only [ht,he,hf,congrArg (x*·) he,congrArg (x*·) hf]

theorem lower_trapezoid (h : bends (derivative p)) :
    p.eval 1-p.eval 0≤((derivative p).eval 0+(derivative p).eval 1)/2 := by
  obtain ⟨x,hx,he⟩ := affine_mean p zero_lt_one ((derivative p).eval 0)
    ((derivative p).eval 1-(derivative p).eval 0)
  linarith only [he,chord_below h hx]

theorem strict_trapezoid (h : bendsMore (derivative p)) :
    p.eval 1-p.eval 0<((derivative p).eval 0+(derivative p).eval 1)/2 := by
  obtain ⟨x,hx,he⟩ := affine_mean p zero_lt_one ((derivative p).eval 0)
    ((derivative p).eval 1-(derivative p).eval 0)
  linarith only [he,chord_strict h hx]

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.mean
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.slopeRemove
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.affine_mean
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.chords
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.chord_below
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.chord_strict
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.lower_trapezoid
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.strict_trapezoid
