import ImpactCurvedHeat

/-! An arbitrary space-time probe sees a single image on the shock
plane. The contact changes the image by selecting one of two transverse
profiles. Its intersection with the shock carries no extra heat. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

variable (H : Sheet) (f g : Profile) (p : Params) (D : ℝ)

def sound (y : Vec) := if y 1 ≤ H.h (y 2) then f.u (y 1) else g.u (y 1)

def reading (φ : Scalar) :=
  Flow.observed (mesh H f g p D) φ - Flow.work (mesh H f g p D) (loads p D) φ

theorem sound_nice : Nice (sound H f g) :=
  Nice.choose (A := {y : Vec | y 1 ≤ H.h (y 2)})
    (isClosed_le (continuous_apply _) (H.smooth.continuous.comp (continuous_apply _))).measurableSet
    (nice (f.smooth.continuous.comp (continuous_apply _)))
    (nice (g.smooth.continuous.comp (continuous_apply _)))

theorem sound_pos (y : Vec) : 0 < sound H f g y := by
  unfold sound
  split
  · exact f.pos _
  exact g.pos _

theorem level_on_front (y : Vec) :
    level (wall H) (face (shock D) y) = y 1 - H.h (y 2) := by
  simp [wall_level,shock_face]

theorem split_reading {φ : Scalar} (hp : Nice φ) (hc : HasCompactSupport φ) :
    area (shock D) (fun y => f.u (y 1)) ((side (wall H) (-1)).indicator φ) +
      area (shock D) (fun y => g.u (y 1)) ((side (wall H) 1).indicator φ) =
      area (shock D) (sound H f g) φ := by
  have hi (u : Profile) (s : ℝ) :=
    area_able (shock D) (l := fun y => u.u (y 1))
      (nice (u.smooth.continuous.comp (continuous_apply _)))
      (hp.restrict (side_open (wall H) s).measurableSet) (support_indicator hc _)
  unfold area
  rw [←integral_add (hi f (-1)) (hi g 1)]
  apply integral_congr_ae
  filter_upwards [shock_ae H D] with y hy
  rw [level_on_front] at hy
  rcases lt_or_gt_of_ne (sub_ne_zero.mp hy) with h|h
  · simp [side,level_on_front,sound,h,h.le,not_lt.mpr h.le]
  simp [side,level_on_front,sound,h,not_le.mpr h,not_lt.mpr h.le]

theorem mode_integral {a : ℝ} {F : Flow.Face Unit → ℝ} (h : mode H f g p D a F)
    {φ : Scalar} (hp : Nice φ) (hc : HasCompactSupport φ) :
    surface (mesh H f g p D) F φ = a * area (shock D) (sound H f g) φ := by
  have w (u : Profile) (ψ : Scalar) :
      surface (wave u p D) F ψ = a * area (shock D) (fun y => u.u (y 1)) ψ := by
    rw [wave,surface_split,surface_leaf,surface_leaf,zero_add,zero_add]
    change area (shock D) (fun y => F (waveEdge u p D y)) ψ = _
    simp only [area,h.1,mul_assoc,integral_const_mul]
  have e : F ∘ meet (wall H) (wave f p D) (wave g p D) = 0 := funext h.2
  rw [mesh,surface_split,w,w,e,←split_reading H f g D hp hc,mul_add]
  simp [area]

theorem heating {φ : Scalar} (hp : Test φ) :
    Flow.heats (mesh H f g p D) (loads p D) φ =
      ![Crossing.heatFactor p * area (shock D) (sound H f g) φ,0,0,0,0] := by
  rw [five_values,mode_integral H f g p D (shock_mode H f g p D)
    (nice hp.smooth.continuous) hp.cpt]

theorem work_integral {φ : Scalar} (hp : Test φ) :
    Flow.work (mesh H f g p D) (loads p D) φ =
      Crossing.reversibleFactor p * area (shock D) (sound H f g) φ := by
  rw [Flow.work,(no_volume H f g p D (V := compression) (fun u s => compression_zero u p s D)).2,
    zero_add,mode_integral H f g p D (pressure_mode H f g p D) (nice hp.smooth.continuous) hp.cpt]

theorem reading_integral {φ : Scalar} (hp : Test φ) :
    reading H f g p D φ = Crossing.heatFactor p * area (shock D) (sound H f g) φ := by
  rw [reading,five H f g p D hp,heating H f g p D hp]
  simp [Fin.sum_univ_succ]

theorem reading_pos {φ : Scalar} (hp : Test φ) (hn : 0 ≤ φ)
    (y : Vec) (hy : 0 < φ (face (shock D) y)) :
    0 < reading H f g p D φ := by
  rw [reading_integral H f g p D hp]
  apply mul_pos (Crossing.factor_pos p)
  have hi := area_able (shock D) (sound_nice H f g) (nice hp.smooth.continuous) hp.cpt
  apply (integral_pos_iff_support_of_nonneg (fun z => mul_nonneg
    (sound_pos H f g z).le (hn _)) hi).mpr
  apply Measure.measure_pos_of_mem_nhds volume (x := y)
  have hh := hp.smooth.continuous.comp (face_cont (shock D))
  filter_upwards [hh.continuousAt.eventually (eventually_gt_nhds hy)] with z hz
  exact (mul_pos (sound_pos H f g z) hz).ne'

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.sound_nice
#print axioms Kasumi.Impact.Atlas.Curved.sound_pos
#print axioms Kasumi.Impact.Atlas.Curved.level_on_front
#print axioms Kasumi.Impact.Atlas.Curved.split_reading
#print axioms Kasumi.Impact.Atlas.Curved.mode_integral
#print axioms Kasumi.Impact.Atlas.Curved.heating
#print axioms Kasumi.Impact.Atlas.Curved.work_integral
#print axioms Kasumi.Impact.Atlas.Curved.reading_integral
#print axioms Kasumi.Impact.Atlas.Curved.reading_pos
