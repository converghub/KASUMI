import medium_acc_flow

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {s w t : ℝ} {x : ℝ → Jet}

def Run (w s t : ℝ) (x : ℝ → Jet) := Path rhs strip (headAt (w/8) w s) t x

theorem shorter (hx : Run w s t x) {r : ℝ} (hr : r ≤ t) : Run w s r x :=
  ⟨hx.1,fun u hu => hx.2 u ⟨hu.1,hu.2.trans hr⟩⟩

/-- Planar and cylindrical profiles have the same clock and Bernoulli
derivative. The common estimates need only a one-sided velocity bound. -/
def Descent (w s t : ℝ) (x : ℝ → Jet) : Prop :=
  x 0 = headAt (w/8) w s ∧ ∀ u ∈ Icc 0 t, x u ∈ strip ∧
    HasDerivAt (fun r => (x r).1) 1 u ∧
    (∃ v, HasDerivAt (fun r => (x r).2.1) v u ∧ v ≤ -2) ∧
    HasDerivAt (fun r => (x r).2.2) (-3*ahead (x u)-2*(x u).1) u

theorem descent_of_run (h : Run w s t x) : Descent w s t x :=
  ⟨h.1,fun u hu => ⟨(h.2 u hu).1,first_rate (h.2 u hu).2,
    ⟨_,first_rate (second_rate (h.2 u hu).2),(falls (h.2 u hu).1).le⟩,
    second_rate (second_rate (h.2 u hu).2)⟩⟩

theorem shared_location (hx : Descent w s t x) (ht : 0 ≤ t) : (x t).1 = w/8 + t := by
  have he := trace_affine (f := fun u => (x u).1) (c := 1) (right_mem_Icc.mpr ht)
    (fun u hu => (hx.2 u hu).2.1)
  simpa only [hx.1,headAt,mul_one] using he

theorem shared_approach (hx : Descent w s t x) (ht : t ∈ Icc 0 (w/2)) :
    ahead (x t) ≤ w - 2*t := by
  have he := cap_path (E := fun u => (x u).2.1) (C := -2) ht.1
    (fun u hu => (hx.2 u hu).2.2.1)
  simp only [hx.1] at he
  change (x t).2.1 ≤ w + t * -2 at he
  exact max_le (by linarith) (by linarith [ht.2])

theorem shared_reserve (hx : Descent w s t x) (ht : t ∈ Icc 0 (w/2)) :
    s+w^2/2 - 13*w*t/4 + 2*t^2 ≤ (x t).2.2 := by
  have he := cap_path (E := fun u => 2*u^2 - (x u).2.2) (C := 13*w/4) ht.1 (by
    intro u hu
    have hb : HasDerivAt (fun r => (x r).2.2) (-3*ahead (x u)-2*(x u).1) u :=
      (hx.2 u hu).2.2.2
    refine ⟨_,(((hasDerivAt_id' u).pow 2).const_mul 2).sub hb,?_⟩
    have h : Descent w s u x :=
      ⟨hx.1,fun r hr => hx.2 r ⟨hr.1,hr.2.trans hu.2⟩⟩
    have hp := shared_approach h ⟨hu.1,hu.2.trans ht.2⟩
    norm_num
    linarith [shared_location h hu.1])
  simp only [hx.1,headAt] at he
  linarith

theorem shared_safety (hx : Descent w s t x) (ht : t ∈ Icc 0 (w/2)) :
    s-w^2 ≤ gap (x t) ∧ 2*(s-w^2) ≤ margin (x t) := by
  have h0 : 0 ≤ ahead (x t) := le_max_right _ _
  have hw : 0 ≤ w := by linarith [ht.1,ht.2]
  have hu := shared_approach hx ht
  have hs := shared_reserve hx ht
  have hp := pow_le_pow_left₀ h0 hu 2
  have ht' := mul_nonneg ht.1 (show 0 ≤ 11*w/4 - 4*t by linarith [ht.2])
  unfold margin gap turn
  rw [shared_location hx ht.1]
  constructor
  · linarith
  · nlinarith only [hs,hp,sq_nonneg w,mul_le_mul_of_nonneg_right hu
      (show 0 ≤ w/8+t from add_nonneg (by positivity) ht.1)]

theorem shared_bounded_speed (hw : 0 < w) (hs : w^2 < s) (hx : Descent w s t x)
    (ht : t ∈ Icc 0 (w/2)) : ‖rhs (x t)‖ ≤ 4 + w^2/(s-w^2) + 5*w := by
  have hg := (shared_safety hx ht).1
  have hp : 0 ≤ ahead (x t) := le_max_right _ _
  have hu : ahead (x t) ≤ w := (shared_approach hx ht).trans (by linarith [ht.1])
  have hc : 0 < s - w^2 := by linarith
  have hz : 0 < gap (x t) := hc.trans_le hg
  have hl := shared_location hx ht.1
  have hq : -w^2/(s-w^2) ≤ turn (x t)/gap (x t) := by
    refine le_trans (b := -w^2/gap (x t)) ?_ ?_
    · simp only [neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg w) hc hg)
    · apply div_le_div_of_nonneg_right _ hz.le
      unfold turn
      nlinarith [pow_le_pow_left₀ hp hu 2, mul_nonneg hp
        (show 0 ≤ (x t).1 by linarith [ht.1])]
  rw [neg_div] at hq
  have hu' := falls (hx.2 t (right_mem_Icc.mpr ht.1)).1
  have hq' : 0 ≤ w^2/(s-w^2) := by positivity
  simp only [rhs] at hu' ⊢
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  simp only [Real.norm_eq_abs,abs_le]
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith [ht.1,ht.2]

theorem location (hx : Run w s t x) (ht : 0 ≤ t) : (x t).1 = w/8 + t :=
  shared_location (descent_of_run hx) ht

theorem approach (hx : Run w s t x) (ht : t ∈ Icc 0 (w/2)) :
    ahead (x t) ≤ w - 2*t :=
  shared_approach (descent_of_run hx) ht

theorem reserve (hx : Run w s t x) (ht : t ∈ Icc 0 (w/2)) :
    s+w^2/2 - 13*w*t/4 + 2*t^2 ≤ (x t).2.2 :=
  shared_reserve (descent_of_run hx) ht

theorem safety (hx : Run w s t x) (ht : t ∈ Icc 0 (w/2)) :
    s-w^2 ≤ gap (x t) ∧ 2*(s-w^2) ≤ margin (x t) :=
  shared_safety (descent_of_run hx) ht

theorem bounded_speed (hw : 0 < w) (hs : w^2 < s) (hx : Run w s t x)
    (ht : t ∈ Icc 0 (w/2)) : ‖rhs (x t)‖ ≤ 4 + w^2/(s-w^2) + 5*w :=
  shared_bounded_speed hw hs (descent_of_run hx) ht

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.shorter
#print axioms Kasumi.FreeBoundary.Medium.Driven.descent_of_run
#print axioms Kasumi.FreeBoundary.Medium.Driven.shared_location
#print axioms Kasumi.FreeBoundary.Medium.Driven.shared_approach
#print axioms Kasumi.FreeBoundary.Medium.Driven.shared_reserve
#print axioms Kasumi.FreeBoundary.Medium.Driven.shared_safety
#print axioms Kasumi.FreeBoundary.Medium.Driven.shared_bounded_speed
#print axioms Kasumi.FreeBoundary.Medium.Driven.location
#print axioms Kasumi.FreeBoundary.Medium.Driven.approach
#print axioms Kasumi.FreeBoundary.Medium.Driven.reserve
#print axioms Kasumi.FreeBoundary.Medium.Driven.safety
#print axioms Kasumi.FreeBoundary.Medium.Driven.bounded_speed
