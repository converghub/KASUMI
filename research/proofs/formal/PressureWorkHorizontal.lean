import PressureWorkTransport

/-! At an interior parameter, one exact pressure solve and a signed storage moment test are necessary and sufficient, even for an exact zero peak. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  {u : Vec E} (p : Vec V) (f : Vec E) {b : ℝ} (hb : b ∈ Domain)
  {z : Vec V} (hz : Solves (interpolate g k hb) u z)

include hs hw hz

theorem peak_interior (h₀ : 0 < b) (h₁ : b < 1) :
    PeakAt (workAt g k u p f) b ↔ sqN (k.s-g.s) z=sqN (k.s-g.s) p := by
  constructor
  · intro hm
    have hh : 0 ≤ spread g k u z := add_nonneg (energy_nn ..) (energy_nn ..)
    have hd := stationary_necessary h₀ h₁ hh (tangent_cap g k hs hw p f hb hz) hm
    rw [rate] at hd
    linarith only [hd]
  intro he t ht
  simpa only [rate,he,sub_self,zero_div,mul_zero,add_zero] using
    rate_upper g k hs hw p f hb hz t ht

theorem peak_at_zero (h₀ : 0 < b) (h₁ : b < 1) :
    (PeakAt (workAt g k u p f) b ∧ workAt g k u p f b=0) ↔
    (sqN (k.s-g.s) z=sqN (k.s-g.s) p ∧
      stored (interpolate g k hb) u p f=value (interpolate g k hb) u z) := by
  rw [peak_interior g k hs hw p f hb hz h₀ h₁,evaluated g k u p f hb hz,error,sub_eq_zero]

theorem endpoint_left (h : b=0) (hr : sqN (k.s-g.s) z ≤ sqN (k.s-g.s) p) :
    PeakAt (workAt g k u p f) b := by
  intro t ht
  refine (rate_upper g k hs hw p f hb hz t ht).trans (add_le_of_nonpos_right ?_)
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h.trans_le ht.1))
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) zero_le_two)

theorem endpoint_right (h : b=1) (hr : sqN (k.s-g.s) p ≤ sqN (k.s-g.s) z) :
    PeakAt (workAt g k u p f) b := by
  intro t ht
  refine (rate_upper g k hs hw p f hb hz t ht).trans (add_le_of_nonpos_right ?_)
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht.2.trans_eq h.symm))
    (div_nonneg (sub_nonneg.mpr hr) zero_le_two)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.peak_interior
#print axioms Kasumi.PressureWork.peak_at_zero
#print axioms Kasumi.PressureWork.endpoint_left
#print axioms Kasumi.PressureWork.endpoint_right
