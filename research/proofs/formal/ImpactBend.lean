import ImpactEchoKernel

/-! Strong curvature of the release curve in the unknown exponent.
Use a three-point chord and differentiate in pressure only. This
avoids singular factors in exponent derivatives near γ = 1. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Real Set

def chord (a b c : ℝ) (f : ℝ → ℝ) := (c-b)*f a + (b-a)*f c - (c-a)*f b
def triple (a b c : ℝ) := (c-b)*(b-a)*(c-a)
def denom (a b c t : ℝ) := (1-a*t)*(1-b*t)*(1-c*t)
def primitive (h g t : ℝ) := (Real.log (1+g*h) - Real.log (1-g*t))/g
def barrier (g t : ℝ) := - Real.log (1-g*t)
def delta (a b c : ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) :=
  chord a b c (fun g => f g t)

structure Three (a b c h : ℝ) : Prop where
  left : Range a b h
  right : Range b c h

variable {a b c h t g : ℝ}

theorem chord_deriv {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (ha : HasDerivAt (f a) (g a) t)
    (hb : HasDerivAt (f b) (g b) t)
    (hc : HasDerivAt (f c) (g c) t) :
    HasDerivAt (delta a b c f) (chord a b c g) t :=
  ((ha.const_mul (c-b)).add (hc.const_mul (b-a))).sub (hb.const_mul (c-a))

theorem triple_pos (p : Three a b c h) : 0 < triple a b c :=
  mul_pos (mul_pos (sub_pos.mpr p.right.order) (sub_pos.mpr p.left.order))
    (sub_pos.mpr (p.left.order.trans p.right.order))

theorem sizes (p : Three a b c h) (ht : t ∈ Icc (-h) h) :
    0 < 1-a*t ∧ 0 < 1-b*t ∧ 0 < 1-c*t ∧ denom a b c t ∈ Ioc 0 8 := by
  have ha := (domain p.left ht).1
  have hb := (domain p.right ht).1
  have hc := (domain p.right ht).2.1
  have hn : -t ∈ Icc (-h) h := ⟨neg_le_neg ht.2,neg_le.mp ht.1⟩
  have h₀ : 1-a*t ≤ 2 := by linarith only [(domain p.left hn).1]
  have h₁ : 1-b*t ≤ 2 := by linarith only [(domain p.right hn).1]
  have h₂ : 1-c*t ≤ 2 := by linarith only [(domain p.right hn).2.1]
  refine ⟨ha,hb,hc,mul_pos (mul_pos ha hb) hc,?_⟩
  exact (mul_le_mul (mul_le_mul h₀ h₁ hb.le zero_le_two) h₂ hc.le
    (by norm_num : (0:ℝ) ≤ 2*2)).trans_eq (by norm_num)

theorem primitive_deriv (h : ℝ) (hg : 1 < g) (ht : 0 < 1-g*t) :
    HasDerivAt (primitive h g) (1/(1-g*t)) t := by
  have hg' := zero_lt_one.trans hg
  have hy := (((hasDerivAt_id' t).const_mul g).const_sub 1).log ht.ne'
  apply ((hy.const_sub (Real.log (1+g*h))).div_const g).congr_deriv
  field_simp
  ring

theorem barrier_deriv (ht : 0 < 1-g*t) :
    HasDerivAt (barrier g) (g/(1-g*t)) t := by
  apply ((((hasDerivAt_id' t).const_mul g).const_sub 1).log ht.ne').neg.congr_deriv
  ring

theorem primitive_chord (p : Three a b c h) (ht : t ∈ Icc (-h) h) :
    HasDerivAt (delta a b c (primitive h)) (triple a b c * t^2 / denom a b c t) t := by
  obtain ⟨ha,hb,hc,_⟩ := sizes p ht
  apply (chord_deriv (g := fun j => 1/(1-j*t)) (primitive_deriv h p.left.first ha)
    (primitive_deriv h p.right.first hb)
    (primitive_deriv h (p.right.first.trans p.right.order) hc)).congr_deriv
  unfold chord triple denom
  field_simp
  ring

theorem barrier_chord (p : Three a b c h) (ht : t ∈ Icc (-h) h) :
    HasDerivAt (delta a b c barrier) (triple a b c * t / denom a b c t) t := by
  obtain ⟨ha,hb,hc,_⟩ := sizes p ht
  apply (chord_deriv (g := fun j => j/(1-j*t)) (barrier_deriv ha)
    (barrier_deriv hb) (barrier_deriv hc)).congr_deriv
  unfold chord triple denom
  field_simp
  ring

theorem primitive_bound (p : Three a b c h) (ht : t ∈ Icc (-h) h) :
    0 ≤ delta a b c (primitive h) t := by
  have e : delta a b c (primitive h) (-h) = 0 := by
    simp [delta,chord,primitive]
  rw [←e]
  apply weakInc ht.1 (f' := fun x => triple a b c * x^2 / denom a b c x)
    (fun x hx => primitive_chord p ⟨hx.1,hx.2.trans ht.2⟩)
  intro x hx
  exact div_nonneg (mul_nonneg (triple_pos p).le (sq_nonneg _))
    (sizes p ⟨hx.1.le,hx.2.le.trans ht.2⟩).2.2.2.1.le

theorem barrier_bound (p : Three a b c h) (ht : t ∈ Icc (-h) h) :
    triple a b c * t^2 / 16 ≤ delta a b c barrier t := by
  let f := fun x => delta a b c barrier x - triple a b c * x^2 / 16
  let g := fun x => (1/denom a b c x-1/8)*(triple a b c*x)
  have d (x : ℝ) (hx : x ∈ Icc (-h) h) : HasDerivAt f (g x) x := by
    apply ((barrier_chord p hx).sub
      ((((hasDerivAt_id' x).pow 2).const_mul (triple a b c)).div_const 16)).congr_deriv
    unfold g
    ring
  have hg (x : ℝ) (hx : x ∈ Icc (-h) h) :
      0 ≤ 1/denom a b c x-1/8 :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (sizes p hx).2.2.2.1 (sizes p hx).2.2.2.2)
  have e : f 0 = 0 := by simp [f,delta,chord,barrier]
  refine sub_nonneg.mp ?_
  change 0 ≤ f t
  rw [←e]
  rcases le_total 0 t with h₁|h₁
  · have r (x : ℝ) (hx : x ∈ Icc 0 t) : x ∈ Icc (-h) h :=
      ⟨(neg_nonpos.mpr p.left.width.le).trans hx.1,hx.2.trans ht.2⟩
    exact weakInc h₁ (f' := g) (fun x hx => d x (r x hx)) (fun x hx =>
      mul_nonneg (hg x (r x (Ioo_subset_Icc_self hx))) (mul_nonneg (triple_pos p).le hx.1.le))
  have r (x : ℝ) (hx : x ∈ Icc t 0) : x ∈ Icc (-h) h :=
    ⟨ht.1.trans hx.1,hx.2.trans p.left.width.le⟩
  apply neg_le_neg_iff.mp
  exact weakInc h₁ (f := fun x => -f x) (f' := fun x => -g x)
    (fun x hx => (d x (r x hx)).neg) (fun x hx => neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (hg x (r x (Ioo_subset_Icc_self hx)))
        (mul_nonpos_of_nonneg_of_nonpos (triple_pos p).le hx.2.le)))

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.chord_deriv
#print axioms Kasumi.Impact.Echo.triple_pos
#print axioms Kasumi.Impact.Echo.sizes
#print axioms Kasumi.Impact.Echo.primitive_deriv
#print axioms Kasumi.Impact.Echo.barrier_deriv
#print axioms Kasumi.Impact.Echo.primitive_chord
#print axioms Kasumi.Impact.Echo.barrier_chord
#print axioms Kasumi.Impact.Echo.primitive_bound
#print axioms Kasumi.Impact.Echo.barrier_bound
