import FiberLimit

namespace Kasumi.Fiber
open Cut Finset

open Set Filter Topology

def mag (p : Pol) := p.map (fun a => |a|)
def lower (p : Pol) (I : Box ℚ) := Q p I.1-width I*Q (mag (slope p)) (bound I)
def bright (p : Pol) (I : Box ℚ) := decide (0 < lower p I)

variable {I : Box ℚ} {x z : ℝ} {B : ℕ → Box ℚ}

theorem majorize (p : Pol) (hx : x ∈ interval I) :
    |E p x| ≤ E (mag p) (bound I) := by
  induction p with
  | nil => simp [mag,E]
  | cons a p ih =>
    simp only [mag] at ih ⊢
    rw [List.map_cons,E,E,List.length_map,Rat.cast_abs]
    refine (abs_add_le ..).trans (add_le_add ?_ ih)
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (box_bound hx) _) (abs_nonneg _)

theorem lower_cast (p : Pol) (I : Box ℚ) :
    (lower p I:ℝ)=E p I.1-(width I:ℝ)*E (mag (slope p)) (bound I) := by
  rw [lower,Rat.cast_sub,Rat.cast_mul,Q_cast,Q_cast]

theorem lower_correct (p : Pol) (hx : x ∈ interval I) : (lower p I:ℝ) ≤ E p x := by
  rw [lower_cast]
  rcases hx.1.eq_or_lt with he|hh
  · have hw : 0 ≤ (width I:ℝ) := by exact_mod_cast sub_nonneg.mpr (box_order hx)
    have hp := (abs_nonneg _).trans (majorize (slope p) hx)
    rw [he]
    exact sub_le_self _ (mul_nonneg hw hp)
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope _ _ hh (continuous_E p).continuousOn
    (fun y _ => differentiates p y)
  have hyp : y ∈ interval I := ⟨hy.1.le,hy.2.le.trans hx.2⟩
  have h₁ := majorize (slope p) hyp
  have h₂ : x-(I.1:ℝ) ≤ width I := by
    rw [width,Rat.cast_sub]
    linarith only [hx.2]
  have h₃ := mul_le_mul h₂ h₁ (abs_nonneg _) ((sub_pos.mpr hh).le.trans h₂)
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hh),mul_div_cancel₀ _ (sub_ne_zero.mpr hh.ne')] at h₃
  linarith only [(neg_le_abs _).trans h₃]

theorem bright_pos {p : Pol} (h : bright p I=true) (hx : x ∈ interval I) : 0 < E p x := by
  have hl := of_decide_eq_true h
  exact (show (0:ℝ) < lower p I by exact_mod_cast hl).trans_le (lower_correct _ hx)

theorem bright_eventual (p : Pol) (h : Focus B z) (hz : 0 < E p z) :
    ∀ᶠ k in atTop, bright p (B k)=true := by
  have a := ((continuous_E p).tendsto _).comp h.to_left
  have b := ((continuous_E (mag (slope p))).tendsto _).comp h.to_bound
  have hl : Tendsto (fun k => (lower p (B k):ℝ)) atTop (𝓝 (E p z)) := by
    simpa only [lower_cast,Function.comp_def,zero_mul,sub_zero] using a.sub (h.to_width.mul b)
  filter_upwards [hl.eventually (lt_mem_nhds hz)] with k hk
  rw [bright,decide_eq_true_eq]
  exact_mod_cast (show (0:ℝ) < lower p (B k) from hk)

end Kasumi.Fiber
#print axioms Kasumi.Fiber.majorize
#print axioms Kasumi.Fiber.lower_cast
#print axioms Kasumi.Fiber.lower_correct
#print axioms Kasumi.Fiber.bright_pos
#print axioms Kasumi.Fiber.bright_eventual
