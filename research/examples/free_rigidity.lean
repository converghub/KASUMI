import free_dilation
import free_balance
import free_labels
import free_kinetic

/-! Rigidity in the full comparison class of material maps satisfying the
weak equations and the pressure-loaded energy inequality. Only initial
data and the exterior pressure schedule are prescribed. -/
noncomputable section
namespace Kasumi.FreeBoundary.Motion
open Coupled hiding elastic
open Set MeasureTheory

variable {m : Motion} {b : Body} {c T t ε : ℝ}

namespace Balance
theorem virial (h : m.Balance b c T ε) (hp : ∀ s ∈ Icc 0 T, 0 < dilation c s) :
    Virial c b.base T ε (m.inertia b) (m.moment b) (m.total b c) (m.kinetic b) (m.stored b)
      (m.internal b) (m.load b c) where
  total _ _ := rfl
  kinetic s hs := (h.regular s hs).excess_nonneg
  elastic _ _ := stored_nonneg
  volume s hs := (h.regular s hs).volume_nonneg (hp s hs)
  inertia s hs := inertia_rate (h.mass s hs)
  force s hs := moment_rate (h.regular s hs) (h.momentum s hs)
  energy := h.energy
end Balance

theorem gap_split :
    m.gap b c t = m.excess b c t + m.stored b t + m.volumeGap b c t := by
  unfold gap relative total excess volumeGap
  ring

namespace Balance
theorem stability (h : m.Balance b c T ε)
    (hp : ∀ s ∈ Icc 0 T, 0 < dilation c s) (ht : t ∈ Icc 0 T) :
    (∫ x, sq (m.vel t x - rate c t • m.pos t x) ∂b.mass) + m.stored b t +
      (∫ x, b.pressure * (m.J t x - dilation c t ^ 3)^2 / (m.J t x * dilation c t ^ 6) ∂b.vol)
        ≤ (m.gap b c 0 + ε * Virial.primitive c t) / Virial.weight c t := by
  rw [← (h.regular t ht).excess_eq,← (h.regular t ht).volume_eq (hp t ht),← gap_split]
  exact (h.virial hp).bound hp ht
end Balance

theorem reference_energy
    (hz : ∀ᵐ x ∂b.vol, m.F t x = dilation c t • eye) :
    m.stored b t = 0 ∧ m.volumeGap b c t = 0 := by
  have hj : ∀ᵐ x ∂b.vol, m.J t x = dilation c t ^ 3 := by
    filter_upwards [hz] with x hx
    rw [J,hx,← radial_gradient c t x]
    exact radial_jac c t x
  have hs : ∀ᵐ x ∂b.shear, m.F t x = dilation c t • eye := by
    rw [ae_iff,Body.shear,Measure.smul_apply]
    have ha := ae_iff.mp hz
    rw [nonpos_iff_eq_zero.mp (le_trans (Measure.restrict_le_self _) ha.le),smul_zero]
  constructor
  · unfold stored
    rw [show (∫ x, m.strain t x ∂b.shear) = ∫ _ : Vec, (0 : ℝ) ∂b.shear from ?_,integral_zero]
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    rw [strain,hx,elastic_scale]
  · unfold volumeGap
    have hc : m.internal b t = b.base / dilation c t ^ 3 := by
      rw [← radial_internal]
      apply integral_congr_ae
      filter_upwards [hj] with x hx
      rw [compression,compression,hx,radial_jac]
    have hd : m.load b c t = b.base / dilation c t ^ 3 := by
      rw [← radial_load]
      apply integral_congr_ae
      filter_upwards [hj] with x hx
      rw [ambient,ambient,hx,radial_jac]
    rw [hc,hd,two_mul,sub_self]

namespace Solution
theorem initial_gap (h : m.Solution b c T) (hT : 0 ≤ T)
    : m.gap b c 0 = 0 := by
  have hr := h.regular 0 (left_mem_Icc.mpr hT)
  have hf : ∀ᵐ x ∂b.vol, m.F 0 x = dilation c 0 • eye :=
    gradient_of_eq hr (fun x hx => by simp [h.start x hx,dilation])
  obtain ⟨he,hv⟩ := reference_energy hf
  have hk := hr.excess_zero.mpr (fun x hx => by rw [h.speed x hx,h.start x hx]; simp [rate,dilation])
  rw [gap_split,hk,he,hv,add_zero,add_zero]
end Solution

namespace Balance
theorem velocity_law (h : m.Balance b c T 0)
    (hp : ∀ s ∈ Icc 0 T, 0 < dilation c s) (hi : m.gap b c 0 = 0)
    (ht : t ∈ Icc 0 T) {x : Vec} (hx : x ∈ b.region) :
    m.vel t x = rate c t • m.pos t x := by
  have h0 : m.gap b c t = 0 := (h.virial hp).zero hp hi ht
  rw [gap_split] at h0
  have hr := h.regular t ht
  have he : m.excess b c t = 0 := by
    linarith only [h0,hr.excess_nonneg,stored_nonneg (m := m) (b := b) (t := t),
      hr.volume_nonneg (hp t ht)]
  exact hr.excess_zero.mp he x hx
end Balance

/-- Divide each particle trajectory by the positive scale. The quotient
has zero derivative throughout the interval, including its endpoints. -/
theorem follow {u : ℝ → Vec} (hp : ∀ s ∈ Icc 0 T, 0 < dilation c s)
    (hu : ∀ s ∈ Icc 0 T, HasDerivAt u (rate c s • u s) s)
    (ht : t ∈ Icc 0 T) : u t = dilation c t • u 0 := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]; simp [dilation]
  let f := fun s => (dilation c s)⁻¹ • u s
  have hf (s) (hs : s ∈ Icc 0 T) : HasDerivAt f (0 : Vec) s := by
    have h0 := (hp s hs).ne'
    refine (((dilation_rate c s).inv h0).smul (hu s hs)).congr_deriv ?_
    rw [smul_smul,← add_smul]
    unfold rate
    rw [show (dilation c s)⁻¹ * (c / dilation c s) + -c / dilation c s ^ 2 = 0 by
      field_simp; ring,zero_smul]
  have hd : DifferentiableOn ℝ f (Icc 0 T) :=
    fun s hs => (hf s hs).differentiableAt.differentiableWithinAt
  have hD (s) (hs : s ∈ Icc 0 T) : fderivWithin ℝ f (Icc 0 T) s = 0 := by
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc (h.trans_le ht.2) s hs) (hf s hs).differentiableAt,
      (hf s hs).hasFDerivAt.fderiv]
    ext
    simp
  have he := (convex_Icc (0:ℝ) T).is_const_of_fderivWithin_eq_zero hd hD ht
    (left_mem_Icc.mpr (h.trans_le ht.2).le)
  have h0 := (hp t ht).ne'
  calc
    u t = dilation c t • f t := (smul_inv_smul₀ h0 (u t)).symm
    _ = _ := by rw [he]; simp [f,dilation]

end Kasumi.FreeBoundary.Motion
end
#print axioms Kasumi.FreeBoundary.Motion.Balance.virial
#print axioms Kasumi.FreeBoundary.Motion.gap_split
#print axioms Kasumi.FreeBoundary.Motion.Balance.stability
#print axioms Kasumi.FreeBoundary.Motion.reference_energy
#print axioms Kasumi.FreeBoundary.Motion.Solution.initial_gap
#print axioms Kasumi.FreeBoundary.Motion.Balance.velocity_law
#print axioms Kasumi.FreeBoundary.Motion.follow
