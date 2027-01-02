import medium_fb_global
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Extend the powers constantly past both endpoints. A path prescribes
no measurability away from the time interval. This convention gives
ambient derivatives even at the endpoints and leaves every prefix unchanged. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set

variable {n : ℕ} (S : Model n) {u : Phase n} {T t : ℝ} {x : ℝ → Phase n}

def spent (x : ℝ → Phase n) (T t : ℝ) :=
  ∫ r in (0:ℝ)..t, loss S (x (min T (max r 0)))

def warmed (x : ℝ → Phase n) (T t : ℝ) :=
  ∫ r in (0:ℝ)..t, heatBulk S (x (min T (max r 0)))

theorem clipped_integral_eq (f : ℝ → ℝ) (ht : t ∈ Icc 0 T) :
    (∫ r in (0:ℝ)..t, f (min T (max r 0))) = ∫ r in (0:ℝ)..t, f r := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro r hr
  simp only [max_eq_left hr.1,min_eq_right (hr.2.trans ht.2)]

theorem clipped_integral_rate {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => ∫ r in (0:ℝ)..s, f (min T (max r 0))) (f t) t := by
  have hc : Continuous (fun r : ℝ => f (min T (max r 0))) :=
    hf.comp_continuous (continuous_const.min (continuous_id.max continuous_const))
      (fun r => ⟨le_min (ht.1.trans ht.2) (le_max_right r 0),min_le_left _ _⟩)
  refine (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).congr_deriv ?_
  rw [max_eq_left ht.1,min_eq_right ht.2]

theorem shell_power_continuous (hx : Path (flow S) (admissible n) u T x) :
    ContinuousOn (fun r => shellDrag S.d (q (x r)) (h (x r))) (Icc 0 T) ∧
    ContinuousOn (fun r => shellLiquid S.d (q (x r)) (h (x r))) (Icc 0 T) ∧
    ContinuousOn (fun r => shellSolid S.d (q (x r)) (h (x r))) (Icc 0 T) := by
  have cq : ContinuousOn (fun r => q (x r)) (Icc 0 T) :=
    fun r hr => (Q_rate S (hx.2 r hr).2 _).continuousAt.continuousWithinAt
  have ch : ContinuousOn (fun r => h (x r)) (Icc 0 T) :=
    fun r hr => (H_rate S (hx.2 r hr).2 _).continuousAt.continuousWithinAt
  have hL := S.good.hL
  have hA := S.good.hA
  have hq (r) (hr : r ∈ Icc 0 T) : 0 < q (x r) := q_pos (hx.2 r hr).1 _
  have hi (r) (hr : r ∈ Icc 0 T) : 0 < q (x r) + 2*S.d.L := by
    have := hq r hr
    positivity
  have ho (r) (hr : r ∈ Icc 0 T) : 0 < q (x r) + 2*(S.d.L+S.d.A) := by
    have := hq r hr
    positivity
  have ci := cq.add (continuousOn_const (c := 2*S.d.L))
  have co := cq.add (continuousOn_const (c := 2*(S.d.L+S.d.A)))
  exact ⟨((continuousOn_const.mul (ch.pow 2)).div_const 2).mul
    ((ci.log (fun r hr => (hi r hr).ne')).sub (cq.log (fun r hr => (hq r hr).ne'))),
    (continuousOn_const.mul (ch.pow 2)).mul ((continuousOn_const.div cq
      (fun r hr => (hq r hr).ne')).sub (continuousOn_const.div ci (fun r hr => (hi r hr).ne'))),
    (continuousOn_const.mul (ch.pow 2)).mul ((continuousOn_const.div ci
      (fun r hr => (hi r hr).ne')).sub (continuousOn_const.div co (fun r hr => (ho r hr).ne')))⟩

theorem heat_bulk_continuous (hx : Path (flow S) (admissible n) u T x) :
    ContinuousOn (fun r => heatBulk S (x r)) (Icc 0 T) := by
  have cx : ContinuousOn x (Icc 0 T) := fun r hr =>
    (hx.2 r hr).2.continuousAt.continuousWithinAt
  unfold heatBulk
  refine continuousOn_finset_sum _ fun i _ => ?_
  have cd : ContinuousOn (fun r => D (x r) i) (Icc 0 T) :=
    (smooth_jump (f := H) (fun j => (contDiff_apply ℝ ℝ j).comp contDiff_snd.snd.fst)
      i).continuous.comp_continuousOn cx
  exact (continuousOn_const.mul (cd.pow 2)).div ((smooth_v i).continuous.comp_continuousOn cx)
    (fun r hr => ((hx.2 r hr).1 i).1.ne')

theorem spent_rate (hx : Path (flow S) (admissible n) u T x) (ht : t ∈ Icc 0 T) :
    HasDerivAt (spent S x T) (loss S (x t)) t := by
  obtain ⟨hd,hl,hs⟩ := shell_power_continuous S hx
  exact clipped_integral_rate ((hd.add hl).add hs) ht

theorem warmed_rate (hx : Path (flow S) (admissible n) u T x) (ht : t ∈ Icc 0 T) :
    HasDerivAt (warmed S x T) (heatBulk S (x t)) t :=
  clipped_integral_rate (heat_bulk_continuous S hx) ht

theorem spent_zero : spent S x T 0 = 0 := intervalIntegral.integral_same

theorem warmed_zero : warmed S x T 0 = 0 := intervalIntegral.integral_same

theorem spent_nonneg (hx : Path (flow S) (admissible n) u T x) (ht : t ∈ Icc 0 T) :
    0 ≤ spent S x T t := by
  rw [spent,clipped_integral_eq (fun r => loss S (x r)) ht]
  exact intervalIntegral.integral_nonneg ht.1 fun r hr =>
    (heat_nonneg S (hx.2 r ⟨hr.1,hr.2.trans ht.2⟩).1).2

theorem warmed_eq (ht : t ∈ Icc 0 T) :
    warmed S x T t = ∫ r in (0:ℝ)..t, heatBulk S (x r) :=
  clipped_integral_eq (fun r => heatBulk S (x r)) ht

theorem warmed_nonneg (hx : Path (flow S) (admissible n) u T x) (ht : t ∈ Icc 0 T) :
    0 ≤ warmed S x T t := by
  rw [warmed_eq S ht]
  exact intervalIntegral.integral_nonneg ht.1 fun r hr =>
    (heat_nonneg S (hx.2 r ⟨hr.1,hr.2.trans ht.2⟩).1).1

theorem spent_eq (hx : Path (flow S) (admissible n) u T x) (ht : t ∈ Icc 0 T) :
    spent S x T t =
      (∫ r in (0:ℝ)..t, shellDrag S.d (q (x r)) (h (x r))) +
      (∫ r in (0:ℝ)..t, shellLiquid S.d (q (x r)) (h (x r))) +
      (∫ r in (0:ℝ)..t, shellSolid S.d (q (x r)) (h (x r))) := by
  obtain ⟨hd,hl,hs⟩ := shell_power_continuous S hx
  have sub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  rw [spent,clipped_integral_eq (fun r => loss S (x r)) ht]
  unfold loss
  rw [intervalIntegral.integral_add ((hd.add hl).mono sub).intervalIntegrable
      (hs.mono sub).intervalIntegrable,
    intervalIntegral.integral_add (hd.mono sub).intervalIntegrable (hl.mono sub).intervalIntegrable]

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.clipped_integral_eq
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.clipped_integral_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.shell_power_continuous
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.heat_bulk_continuous
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.spent_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.warmed_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.spent_zero
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.warmed_zero
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.spent_nonneg
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.warmed_eq
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.warmed_nonneg
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.spent_eq
