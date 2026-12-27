import MomentPole

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G : ℝ → ℝ}

theorem slope_at (h : 1<x) (hxy : x<y) (hd : ∀ t, 1<t → HasDerivAt F (G t) t) :
    ∃ z ∈ Ioo x y, G z*(y-x)=F y-F x := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F G hxy (fun t ht =>
      (hd t (h.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (h.trans ht.1))
  exact ⟨z,hz,(eq_div_iff (sub_pos.mpr hxy).ne').mp he⟩

theorem slope_strict (hx : 1<x) (hy : x<y) (hz : y<z)
    (hd : ∀ t, 1<t → HasDerivAt F (G t) t) (hg : StrictMonoOn G (Ioi 1)) :
    (z-x)*F y < (z-y)*F x + (y-x)*F z := by
  obtain ⟨u,hu,he⟩ := slope_at hx hy hd
  obtain ⟨v,hv,hf⟩ := slope_at (hx.trans hy) hz hd
  have hh := hg (hx.trans hu.1) ((hx.trans hy).trans hv.1) (hu.2.trans hv.1)
  have h₁ := mul_pos (mul_pos (sub_pos.mpr hh) (sub_pos.mpr hy)) (sub_pos.mpr hz)
  linear_combination h₁ -(z-y)*he + (y-x)*hf

theorem pole_curved (k : ℕ) (hx : 1<x) (hy : x<y) (hz : y<z) :
    (z-x)*pole k y < (z-y)*pole k x + (y-x)*pole k z := by
  refine slope_strict hx hy hz (G:=fun t => -((k:ℝ)+1)*pole (k+1) t)
    (fun _ ht => (pole_regular _ ht).hasDerivAt) ?_
  intro p hp q hq hpq
  exact mul_lt_mul_of_neg_left (pole_decreasing _ hp hq hpq) (neg_lt_zero.mpr (by positivity))

def steep (k : ℕ) (z : ℝ) : ℝ := ((k:ℝ)+1)*pole (k+1) z

theorem steep_pos (k : ℕ) (hz : 1<z) : 0<steep k z := by
  have hz' : 0<z+3 := by linarith
  unfold steep pole
  positivity

theorem steep_le (k : ℕ) (hx : 1<x) (h : x<y) (he : y≤z) :
    steep k z*(y-x) ≤ pole k x-pole k y := by
  obtain ⟨u,hu,hh⟩ := slope_at hx h (F:=pole k) (G:=fun t => -((k:ℝ)+1)*pole (k+1) t)
    (fun _ ht => (pole_regular _ ht).hasDerivAt)
  have hv := pole_decreasing (k+1) (hx.trans hu.1) ((hx.trans h).trans_le he) (hu.2.trans_le he)
  unfold steep
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv.le
    (show 0≤(k:ℝ)+1 by positivity)) (sub_pos.mpr h).le
  linarith only [ht,hh]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.slope_at
#print axioms Kasumi.Buried.Moment.slope_strict
#print axioms Kasumi.Buried.Moment.pole_curved
#print axioms Kasumi.Buried.Moment.steep_pos
#print axioms Kasumi.Buried.Moment.steep_le
