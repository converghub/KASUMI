import echo_jump
import echo_clock
import echo_mechanics

/-! The incoming characteristic is given. The moving compression front, its
speed and the returning characteristic are unknown. Only the two physical
jump relations and the initial position are prescribed. -/
noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory Kasumi.Bath

structure Tracks (w : Signal) (s D b : ℝ → ℝ) : Prop where
  cont : ContinuousOn s slab
  start : s 0 = 0
  jump : ∀ t ∈ Ioo (0:ℝ) 1,
    let a := w.a (t-s t)
    HasDerivAt s (D t) t ∧ velocity a (b t) = D t*(offset + load a (b t)) ∧
      load a (b t) = D t*velocity a (b t)

theorem front_tracks (w : Signal) :
    Tracks w (front w) (fun t => ratio (w.a (foot w 1 t)))
      (fun t => echo (w.a (foot w 1 t))) := by
  refine ⟨(continuous_iff_continuousAt.mpr fun t => (front_deriv w t).continuousAt).continuousOn,
    ?_,fun t _ => ?_⟩
  · have hz := foot_clock w one_pos.le 0
    rw [clock_zero] at hz
    simp [front,hz,primitive]
  · dsimp only
    rw [incident_front]
    exact ⟨front_deriv w t,front_jump (w.range _)⟩

theorem tracked_clock_deriv (w : Signal) {s D b : ℝ → ℝ} (h : Tracks w s D b)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => clock w 1 (r-s r)) 1 t := by
  obtain ⟨hs,he,hp⟩ := h.jump t ht
  have hd := (unique_jump (w.range _) he hp).1
  apply ((clock_deriv w 1 _).comp t ((hasDerivAt_id' t).sub hs)).congr_deriv
  have hy : 0 < 1 + w.a (t-s t) := by linarith only [(w.range (t-s t)).1]
  rw [hd,ratio]
  field_simp

theorem capture (w : Signal) {s D b : ℝ → ℝ} (h : Tracks w s D b) :
    EqOn s (front w) slab ∧ ∀ t ∈ Ioo (0:ℝ) 1,
      D t = ratio (w.a (foot w 1 t)) ∧ b t = echo (w.a (foot w 1 t)) := by
  have hc : Continuous (clock w 1) := continuous_iff_continuousAt.mpr
    fun r => (clock_deriv w 1 r).continuousAt
  have hu (t : ℝ) (ht : t ∈ slab) : t - s t = foot w 1 t := by
    have hv : ContinuousOn (fun r => clock w 1 (r-s r)) (Icc 0 t) :=
      hc.comp_continuousOn (continuousOn_id.sub (h.cont.mono (Icc_subset_Icc_right ht.2)))
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hv
      (fun r hr => tracked_clock_deriv w h ⟨hr.1,hr.2.trans_le ht.2⟩)
      (intervalIntegrable_const (μ := volume) (c := (1:ℝ)))
    simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one,h.start,sub_zero,clock_zero] at he
    exact (clock_strict w one_pos.le).injective (he.symm.trans (clock_foot w one_pos.le t).symm)
  constructor
  · intro t ht
    linarith only [hu t ht,incident_front w t]
  · intro t ht
    obtain ⟨_,he,hp⟩ := h.jump t ht
    have hh := unique_jump (w.range _) he hp
    rwa [hu t ⟨ht.1.le,ht.2.le⟩] at hh

end Kasumi.Echo
end
#print axioms Kasumi.Echo.front_tracks
#print axioms Kasumi.Echo.tracked_clock_deriv
#print axioms Kasumi.Echo.capture
