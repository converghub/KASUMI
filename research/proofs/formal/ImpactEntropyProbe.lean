import ImpactEntropyWeak

/-! A continuously differentiable test that vanishes outside the open
observation box and is positive at every interior point. A positive
sample on the relative interior of a front gives a positive integral. -/
noncomputable section
namespace Kasumi.Impact
open Coupled Wedge MeasureTheory Set Filter Topology

namespace Entropy

def ramp (x : ℝ) := max 0 x ^ 2

theorem ramp_rate (x : ℝ) : HasDerivAt ramp (2 * max 0 x) x := by
  have sq (t : ℝ) : HasDerivAt (fun y : ℝ => y^2) (2*t) t := by
    simpa using hasDerivAt_pow 2 t
  have neg (t : ℝ) (ht : t ≤ 0) : ramp t = 0 := by simp [ramp,max_eq_left ht]
  have pos (t : ℝ) (ht : 0 ≤ t) : ramp t = t^2 := by rw [ramp,max_eq_right ht]
  rcases lt_trichotomy x 0 with h|h|h
  · rw [max_eq_left h.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    exact (eventually_lt_nhds h).mono fun y hy => neg y hy.le
  · subst x
    have l : HasDerivWithinAt ramp 0 (Iic 0) 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem neg right_mem_Iic
    have r : HasDerivWithinAt ramp (2*0) (Ici 0) 0 :=
      (sq 0).hasDerivWithinAt.congr_of_mem pos left_mem_Ici
    rw [mul_zero] at r
    rw [max_self,mul_zero,←hasDerivWithinAt_univ,←Iic_union_Ici (a := (0:ℝ))]
    exact l.union r
  rw [max_eq_right h.le]
  exact (sq x).congr_of_eventuallyEq ((eventually_gt_nhds h).mono fun y hy => pos y hy.le)

theorem ramp_smooth : ContDiff ℝ 1 ramp := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (ramp_rate x).differentiableAt,?_⟩
  rw [show deriv ramp = fun x => 2 * max 0 x from funext (fun x => (ramp_rate x).deriv)]
  exact continuous_const.mul (continuous_const.max continuous_id)

theorem ramp_pos (x : ℝ) : 0 < ramp x ↔ 0 < x := by
  rcases le_or_gt x 0 with h|h
  · simp [ramp,max_eq_left h,not_lt.mpr h]
  rw [ramp,max_eq_right h.le]
  exact iff_of_true (sq_pos_of_pos h) h

def gate (a b x : ℝ) := ramp (x-a) * ramp (b-x)

theorem gate_smooth (a b : ℝ) : ContDiff ℝ 1 (gate a b) :=
  (ramp_smooth.comp (contDiff_id.sub contDiff_const)).mul
    (ramp_smooth.comp (contDiff_const.sub contDiff_id))

theorem gate_nonneg (a b x : ℝ) : 0 ≤ gate a b x := mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem gate_pos (a b x : ℝ) : 0 < gate a b x ↔ a < x ∧ x < b := by
  have h : 0 ≤ ramp (x-a) := sq_nonneg _
  simp only [gate,mul_pos_iff,not_lt.mpr h,false_and,or_false,ramp_pos,sub_pos]

end Entropy

namespace Window
open Entropy

variable {S : Stack} (w : Window S)

def probe : Scalar := fun z =>
  gate w.start w.finish (z 0) * (gate w.left w.right (z 1) *
    (gate 0 1 (z 2) * gate 0 1 (z 3)))

theorem probe_smooth : ContDiff ℝ 1 w.probe := by
  have h (a b : ℝ) (i : Slot) : ContDiff ℝ 1 (fun z : X => gate a b (z i)) :=
    (gate_smooth a b).comp (contDiff_apply ℝ ℝ i)
  exact (h _ _ 0).mul ((h _ _ 1).mul ((h _ _ 2).mul (h _ _ 3)))

theorem probe_nonneg (z : X) : 0 ≤ w.probe z :=
  mul_nonneg (gate_nonneg _ _ _) (mul_nonneg (gate_nonneg _ _ _)
    (mul_nonneg (gate_nonneg _ _ _) (gate_nonneg _ _ _)))

theorem probe_pos (z : X) : 0 < w.probe z ↔ w.inside z := by
  simp only [probe,mul_pos_iff,not_lt.mpr (gate_nonneg _ _ _),false_and,or_false,
    gate_pos,inside,and_assoc]

theorem probe_supported : w.Supported w.probe :=
  fun z hz => le_antisymm (le_of_not_gt (mt (w.probe_pos z).mp hz)) (w.probe_nonneg z)

end Window

theorem span_positive_at {a b : ℝ} (l : Line) {φ : Scalar} (hc : Continuous φ)
    (hn : ∀ z, 0 ≤ φ z) (y : Vec) (ht : a < y 0 ∧ y 0 < b)
    (hu : 0 < y 1 ∧ y 1 < 1) (hv : 0 < y 2 ∧ y 2 < 1)
    (hp : 0 < φ (location l y)) : 0 < span a b l φ := by
  have h (i : Axis) {p q : ℝ} (hi : p < y i ∧ y i < q) :
      ∀ᶠ z : Vec in 𝓝 y, z i ∈ Icc p q :=
    (continuous_apply i).continuousAt.preimage_mem_nhds (Icc_mem_nhds hi.1 hi.2)
  have k : Continuous (fun y => φ (location l y)) := hc.comp (location_cont l)
  have hi : IntegrableOn (fun y => φ (location l y)) (footprint a b) volume := k.integrableOn_Icc
  apply (integral_pos_iff_support_of_nonneg (fun _ => hn _) hi).mpr
  rw [Measure.restrict_apply' (show MeasurableSet (footprint a b) from measurableSet_Icc)]
  apply Measure.measure_pos_of_mem_nhds volume (x := y)
  filter_upwards [h 0 ht,h 1 hu,h 2 hv,k.continuousAt.eventually (eventually_gt_nhds hp)]
    with z hz hu hv hk
  exact ⟨hk.ne',(footprint_iff z).mpr ⟨hz,hu,hv⟩⟩

end Kasumi.Impact
#print axioms Kasumi.Impact.Entropy.ramp_rate
#print axioms Kasumi.Impact.Entropy.ramp_smooth
#print axioms Kasumi.Impact.Entropy.ramp_pos
#print axioms Kasumi.Impact.Entropy.gate_smooth
#print axioms Kasumi.Impact.Entropy.gate_nonneg
#print axioms Kasumi.Impact.Entropy.gate_pos
#print axioms Kasumi.Impact.Window.probe_smooth
#print axioms Kasumi.Impact.Window.probe_nonneg
#print axioms Kasumi.Impact.Window.probe_pos
#print axioms Kasumi.Impact.Window.probe_supported
#print axioms Kasumi.Impact.span_positive_at
