import ImpactFluxTail
import ImpactFluxMap

/-! Two certified rational fluxes per truncation. They use the current consecutive coefficient ratio and its limit in either order. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable {α w u v : ℝ} {n : ℕ}


def estimate (α : ℝ) (n : ℕ) (t w : ℝ) :=
  3-(1-w)*(series α n w + coeff α n*w^n/(1-t*w))

def lowerFlux (α : ℝ) (n : ℕ) (w : ℝ) := estimate α n (max α (rate α n)) w
def upperFlux (α : ℝ) (n : ℕ) (w : ℝ) := estimate α n (min α (rate α n)) w

theorem estimate_sign (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ)
    (ht : t ∈ Icc (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1) :
    ∃ x ∈ Ioo 0 w, ∃ c > (0:ℝ), value α w - estimate α n t w = c*factor α n t x := by
  obtain ⟨x,hx,c,hc,he⟩ := tail_test ha n ht hw
  have hp := foundation_pos ha
  have hz := denom_pos ht (Ioo_subset_Ico_self hw)
  have hq := hw.1
  refine ⟨x,hx,(1-w)/(foundation α*w^3)*c,
    mul_pos (div_pos (sub_pos.mpr hw.2) (by positivity)) hc,?_⟩
  rw [mul_assoc,← he,value,estimate,liftTail,base,step,pow_add]
  field_simp
  ring

theorem lower_bound (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ)
    (ht : t ∈ Icc (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1) (hu : α ≤ t)
    (hv : rate α n ≤ t) : estimate α n t w ≤ value α w := by
  obtain ⟨x,hx,c,hc,he⟩ := estimate_sign ha n ht hw
  apply sub_nonneg.mp
  rw [he,factor]
  have hz := denom_pos ht ⟨hx.1.le,hx.2.trans hw.2⟩
  have hp := sub_nonneg.mpr hu
  have hq := sub_nonneg.mpr hv
  have hh := ht.1
  have hx' := hx.1
  positivity

theorem upper_bound (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ)
    (ht : t ∈ Icc (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1) (hu : t ≤ α)
    (hv : t ≤ rate α n) : value α w ≤ estimate α n t w := by
  obtain ⟨x,hx,c,hc,he⟩ := estimate_sign ha n ht hw
  apply sub_nonpos.mp
  rw [he,factor]
  have hz := denom_pos ht ⟨hx.1.le,hx.2.trans hw.2⟩
  exact mul_nonpos_of_nonneg_of_nonpos hc.le (add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hv)) hz.le)
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr hu)) hx.1.le))

theorem certified (ha : α ∈ Ioo (0:ℝ) 1) (n : ℕ) (hw : w ∈ Ioo (0:ℝ) 1) :
    value α w ∈ Icc (lowerFlux α n w) (upperFlux α n w) := by
  have hr := rate_mem (Ioo_subset_Icc_self ha) n
  exact ⟨lower_bound ha n ⟨ha.1.le.trans (le_max_left _ _),max_le ha.2.le hr.2.le⟩
    hw (le_max_left _ _) (le_max_right _ _),
    upper_bound ha n ⟨le_min ha.1.le hr.1.le,(min_le_left _ _).trans ha.2.le⟩
    hw (min_le_left _ _) (min_le_right _ _)⟩

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.estimate_sign
#print axioms Kasumi.Impact.CubicFlux.lower_bound
#print axioms Kasumi.Impact.CubicFlux.upper_bound
#print axioms Kasumi.Impact.CubicFlux.certified
