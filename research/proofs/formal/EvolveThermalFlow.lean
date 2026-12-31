import EvolveThermalLift

/-! Two exact solutions for one continuous local law. At the common
initial energy this law fails the Lipschitz condition even in a single
energy coordinate. -/
noncomputable section
namespace Kasumi.General.Thermal
open Coupled MeasureTheory

def flow (b : Bool) := lift (shift b)
def center (t : ℝ) : X := Pi.single 0 t

theorem center_mem {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : center t ∈ box := by
  simp [box, center, Pi.single_apply, h₀, h₁]

theorem beta_center (t : ℝ) : beta (center t) = 1 := by
  simp +decide [center, beta, Pi.single_apply]

theorem exchange_steep (t : ℝ) {ε K : ℝ} (he : 0 < ε) (hk : 0 ≤ K) :
    ∃ u : ℝ, 1 < u ∧ u < 1 + ε ∧
      K * |u - 1| < |exchange (center t) u 0 - exchange (center t) 1 0| := by
  let d := min 1 (min (ε/2) (1/(K+1)))
  have hd : 0 < d := by unfold d; positivity
  have h₁ : d ≤ 1 := min_le_left _ _
  have h₂ : d ≤ ε/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : d ≤ 1/(K+1) := (min_le_right _ _).trans (min_le_right _ _)
  have h₄ := (le_div_iff₀ (by linarith : 0 < K + 1)).mp h₃
  have h₅ : K * d < 2 := by linarith
  refine ⟨1 + d^2, by nlinarith, by nlinarith, ?_⟩
  simp [exchange, direction, beta_center, Real.sqrt_sq hd.le, abs_of_pos (mul_pos zero_lt_two hd)]
  nlinarith [mul_lt_mul_of_pos_right h₅ hd]

theorem exchange_non_lipschitz (t : ℝ) :
    ¬ LocallyLipschitz (fun u => exchange (center t) u 0) := by
  intro h
  obtain ⟨K, s, hs, hK⟩ := h 1
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨u, hu, hu', hbad⟩ := exchange_steep t he K.coe_nonneg
  have hm : u ∈ s := hb (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu)]
                            linarith)
  have hi := hK.dist_le_mul u hm 1 (mem_of_mem_nhds hs)
  simp only [Real.dist_eq] at hi
  exact (not_le.mpr hbad) hi

variable (b : Bool)

theorem problem : Problem (flow b) :=
  lift_problem _ (shift_c1 b) (shift_equation b) (fun x _ => shift_zero b x)

theorem solution : Solution (flow b) := (problem b).solved

theorem interior (c : Unit) {x : X} (h : x ∈ box) : Interior (flow b) c x :=
  lift_interior _ (shift_c1 b) c (shift_equation b x h)

theorem admissible {φ : Scalar} (h : Test box φ) : Admissible (flow b) φ :=
  ⟨solution b, lift_compatible _, h, lift_finite _ φ⟩

theorem system {φ : Scalar} (h : Test box φ) : WeakSystem (flow b) φ :=
  lift_system _ (shift_c1 b) (shift_equation b) h

theorem initial {x : X} (h : x ∈ box) (ht : x 0 = 0) (i : Axis) :
    values (flow false) x i = values (flow true) x i :=
  same_data (problem false) (problem true) h (.inl ht) i

theorem boundary {x : X} (h : x ∈ box) (hs : lateral x) (i : Axis) :
    values (flow false) x i = values (flow true) x i :=
  same_data (problem false) (problem true) h (.inr hs) i

theorem center_gap (t : ℝ) : (field true 0).e (center t) - (field false 0).e (center t) = t^2 := by
  simp +decide [field, liftField, shift, amplitude, base, direction, center, beta, Pi.single_apply]

theorem separation :
    ((flow true).field () 0).e (center 1) - ((flow false).field () 0).e (center 1) = 1 :=
  (center_gap 1).trans (one_pow _)

theorem nonunique : ∃ p q, Problem p ∧ Problem q ∧ p ≠ q := by
  refine ⟨flow true, flow false, problem true, problem false, ?_⟩
  intro h
  have he := separation
  rw [h, sub_self] at he
  exact zero_ne_one he

end Kasumi.General.Thermal
#print axioms Kasumi.General.Thermal.center_mem
#print axioms Kasumi.General.Thermal.beta_center
#print axioms Kasumi.General.Thermal.exchange_steep
#print axioms Kasumi.General.Thermal.exchange_non_lipschitz
#print axioms Kasumi.General.Thermal.problem
#print axioms Kasumi.General.Thermal.solution
#print axioms Kasumi.General.Thermal.interior
#print axioms Kasumi.General.Thermal.admissible
#print axioms Kasumi.General.Thermal.system
#print axioms Kasumi.General.Thermal.initial
#print axioms Kasumi.General.Thermal.boundary
#print axioms Kasumi.General.Thermal.center_gap
#print axioms Kasumi.General.Thermal.separation
#print axioms Kasumi.General.Thermal.nonunique
