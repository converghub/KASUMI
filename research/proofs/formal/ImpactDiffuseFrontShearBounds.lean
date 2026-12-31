import ImpactDiffuseFrontShearBounded

/-!
Uniform laboratory Mach and vorticity bounds in the open regions, accounting for the
difference of the two retarded times. The exact amplification ratio is a trace statement. The
interior need not share the sign or peak of the trace.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (b Ω ε : ℝ) (j : Bool) (x : X)

theorem euclidean (u v : ℝ) :
    |u| ≤ Real.sqrt (u*u + v*v) ∧ Real.sqrt (u*u + v*v) ≤ |u|+|v| := by
  constructor
  · apply Real.abs_le_sqrt
    rw [sq]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (abs_nonneg _) (abs_nonneg _),?_⟩
  nlinarith only [sq_abs u,sq_abs v,mul_nonneg (abs_nonneg u) (abs_nonneg v)]

theorem lab_margin (P : Waves) (hm : |(body D P false).v x 2| < D.c*ε) :
    DiffuseFront.laboratory D ≤ laboratory D P x ∧
    laboratory D P x < DiffuseFront.laboratory D + ε/3 := by
  let u := velocity D false 0
  let v := velocityZ D P false x
  have hv : |v| < D.c*ε := hm
  have ht : laboratory D P x =
      Real.sqrt (u*u + v*v)/(3*D.c) := by
    simp +decide [laboratory,incident_speed,dot,body,motion,Fin.sum_univ_three,u,v]
  obtain ⟨hl,hu⟩ := euclidean u v
  have hc : 0 < 3*D.c := mul_pos (by norm_num) D.c_pos
  rw [ht,DiffuseFront.laboratory,incident_speed]
  refine ⟨div_le_div_of_nonneg_right hl hc.le,?_⟩
  calc
    _ < (|u|+D.c*ε)/(3*D.c) := (div_lt_div_iff_of_pos_right hc).mpr
      (hu.trans_lt (add_lt_add_left hv _))
    _ = _ := by rw [add_div]; congr 1; field_simp [(D.c_pos).ne']; ring

theorem lab_everywhere (he : 0 < ε) :
    DiffuseFront.laboratory D ≤ laboratory D (balanced D b Ω ε) x ∧
    laboratory D (balanced D b Ω ε) x < DiffuseFront.laboratory D + ε/3 :=
  lab_margin D ε x _ (globally_small D b Ω ε false x he).2

def amplitude (p q : ℝ) := (fast D*weight p - slow D*weight q)/(2*D.c)

theorem amplitude_bound (p q : ℝ) : |amplitude D p q| ≤ fast D/(2*D.c) := by
  have hc : 0 < 2*D.c := mul_pos two_pos D.c_pos
  have hp := (window p)
  have hq := (window q)
  rw [amplitude,abs_div,abs_of_pos hc,div_le_div_iff_of_pos_right hc,abs_le]
  have hf : slow D ≤ fast D := by unfold slow fast; linarith only [D.c_pos]
  have h₁ := mul_nonneg (fast_pos D).le hp.1.le
  have h₂ := mul_nonneg (slow_pos D).le hq.1.le
  have h₃ := mul_le_of_le_one_right (fast_pos D).le hp.2
  have h₄ := mul_le_of_le_one_right (slow_pos D).le hq.2
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hf]

theorem interior_curl (he : 0 < ε) :
    curl (body D (balanced D b Ω ε) j) x 1 =
      (stretchX D j)⁻¹ * (Ω * amplitude D
        (argument D b Ω ε (phase D j (slow D) x))
        (argument D b Ω ε (phase D j (fast D) x))) := by
  rw [profile]
  simp only [balanced,pulse_rate D b Ω ε _ he,gain,←gap,amplitude]
  rw [Regime.k]
  have hs := (slow_pos D).ne'
  have hf := (fast_pos D).ne'
  have hc := D.c_pos.ne'
  congr 1
  field_simp
  ring

theorem interior_bound (he : 0 < ε) :
    |curl (body D (balanced D b Ω ε) j) x 1| ≤
      (stretchX D j)⁻¹ * (|Ω| * (fast D/(2*D.c))) := by
  rw [interior_curl D b Ω ε j x he,abs_mul,abs_of_pos (inv_pos.mpr (stretch_pos D j)),abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (amplitude_bound D _ _) (abs_nonneg _)) (inv_pos.mpr (stretch_pos D j)).le

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.euclidean
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.lab_margin
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.lab_everywhere
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.amplitude_bound
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.interior_curl
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.interior_bound
