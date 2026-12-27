import PressureExactCheck

/-! The component implementation furnishes exact pressure witnesses and the original peak-location invariant. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {a : Data V E} (l : Labels a) (c : Engine a)

theorem fast_solves {t : ℚ} (ht : (t:ℝ) ∈ Domain) :
    Solves (interpolate (first a) (last a) ht) (embed a.u) (embed (fastTable l c t).get) := by
  by_cases h₀ : t=0
  · subst t
    have hg : interpolate (first a) (last a) ht=first a := by simp [interpolate,convex]
    rw [fastTable,if_pos rfl,hg]
    exact (shifted_table l (left_data a) (right_data a) c).1
  by_cases h₁ : t=1
  · subst t
    have hg : interpolate (first a) (last a) ht=last a := by
      simp [interpolate,convex,first,last]
    rw [fastTable,if_neg one_ne_zero,if_pos rfl,hg]
    exact (shifted_table l (right_data a) (left_data a) c).1
  rw [fastTable,if_neg h₀,if_neg h₁,base_table (path_data a t ht)]
  exact solved ..

theorem fast_rate (t : ℚ) :
    ((quick l c t).slope:ℝ) =
      rate (first a) (last a) (embed a.p) (embed (fastTable l c t).get) := by
  simp only [quick,evaluate,speedQ,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat,
    square_embed,embed_sub,rate]
  rfl

theorem fast_calibrated : Calibrated (objective a) (quick l c) (scale a) := by
  rw [fast_same]
  exact calibrated_mesh c

theorem fast_verified (q : ℚ) :
    Certificate (objective a) q (runFast l c q) := by
  rw [fast_result]
  exact verified c q

theorem fast_located (q : ℚ) {x : ℝ} (hx : x ∈ Domain) (hp : PeakAt (objective a) x) :
    Located (quick l c) x (runFast l c q) :=
  locate_report (fast_calibrated l c) hx hp (start_window hx) (fast_terminates l c q)

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.fast_solves
#print axioms Kasumi.PressureExact.fast_rate
#print axioms Kasumi.PressureExact.fast_calibrated
#print axioms Kasumi.PressureExact.fast_verified
#print axioms Kasumi.PressureExact.fast_located
