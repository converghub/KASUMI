import PressureWorkEdgeBound

/-! At either endpoint the one-sided sign test is also necessary when the pressure gauge is adapted to the opposite storage. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  {u : Vec E} (p : Vec V) (f : Vec E) {z : Vec V}

include hs hw

theorem left_maximum (hz : Adapted g k u z) :
    PeakAt (workAt g k u p f) 0 ↔ rate g k p z ≤ 0 := by
  have h₀ : (0:ℝ) ∈ Domain := ⟨le_rfl,zero_le_one⟩
  have hi : Solves (interpolate g k h₀) u z := by rw [first_graph]; exact hz.1
  constructor
  · intro hm
    by_contra! hp
    obtain ⟨w,hw'⟩ := (load_iff g _).mp hz.2
    obtain ⟨t,ht,he,hh⟩ := ascent_step (by norm_num : (0:ℝ) < 1/2)
      (energy_nn g w) hp.ne'
    have ht' : t ∈ Domain := ⟨ht.le,by linarith only [he]⟩
    rw [abs_of_pos hp] at hh
    have hd := tangent_gap g k hs hw p f h₀ hi t ht'
    have hq := solved (interpolate g k ht') u 0
    have hx := left_movement g k hs ht' hq hz.1 hw'
    have hv := energy_nn (interpolate g k ht') (solution (interpolate g k ht') u 0-z)
    have hy : 1/2 ≤ 1-t := by linarith only [he]
    linarith only [hh,hd,hx,hm t ht',mul_le_mul_of_nonneg_right hy hv]
  intro h
  rw [rate] at h
  exact endpoint_left g k hs hw p f h₀ hi rfl (by linarith only [h])

theorem right_maximum (hz : Adapted k g u z) :
    PeakAt (workAt g k u p f) 1 ↔ 0 ≤ rate g k p z := by
  have h₁ : (1:ℝ) ∈ Domain := ⟨zero_le_one,le_rfl⟩
  have hi : Solves (interpolate g k h₁) u z := by rw [last_graph g k hs]; exact hz.1
  constructor
  · intro hm
    by_contra! hp
    obtain ⟨w,hw'⟩ := (load_iff k _).mp hz.2
    obtain ⟨t,ht,he,hh⟩ := ascent_step (by norm_num : (0:ℝ) < 1/2)
      (energy_nn k w) hp.ne
    have ht' : 1-t ∈ Domain := ⟨by linarith only [he],by linarith only [ht]⟩
    rw [abs_of_neg hp] at hh
    have hd := tangent_gap g k hs hw p f h₁ hi (1-t) ht'
    have hq := solved (interpolate g k ht') u 0
    have hx := right_movement g k hs ht' hq hz.1 hw'
    have hv := energy_nn (interpolate g k ht') (solution (interpolate g k ht') u 0-z)
    have hy : 1/2 ≤ 1-t := by linarith only [he]
    linarith only [hh,hd,hx,hm (1-t) ht',mul_le_mul_of_nonneg_right hy hv]
  intro h
  rw [rate] at h
  exact endpoint_right g k hs hw p f h₁ hi rfl (by linarith only [h])

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.left_maximum
#print axioms Kasumi.PressureWork.right_maximum
