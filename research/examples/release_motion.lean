import release_interaction

/-! The placement obtained by integrating the stretch has no jump at
impact. It remains one-to-one through the expanding continuous fan. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set MeasureTheory

def expansion (b : Branch) (s X : ℝ) :=
  ∫ r in lo b..hi b, -2/r^3 * ramp X (edge+soundRay r*s)

theorem fan_total (b : Branch) : (∫ r in lo b..hi b, -2/r^3) =
    stretch (fluid (offset b) (hi b)) - stretch (fluid (offset b) (lo b)) := by
  simpa [densitySlope,value] using density_change ⟨1,0,0⟩ (offset b)
    (lo_spec b).1.1 (lo_spec b).1.2.le

theorem reconnect (b : Branch) (X : ℝ) :
    newPlace b 0 X = place gasState (pattern b edge) (hit b) X := by
  have h₁ : point (back b) (hit b) = edge := (zero_add _).trans (arrival b).2
  have h₂ : point (surface edge) (hit b) = edge := by simp [surface,contact,point]
  have h₃ : point (gasShock b edge) 0 = edge := by simp [gasShock,reflected,point]
  have h₄ : point (gasContact b edge) 0 = edge := by simp [gasContact,contact,point]
  have h₅ : (surface edge).r = (back b).l := rfl
  have h₆ : (surface edge).l = (gasShock b edge).l := rfl
  have hv : gasState.u = 0 := rfl
  simp only [newPlace,mul_zero,add_zero,intervalIntegral.integral_mul_const,fan_total]
  rw [← (endpoints b edge).2.1,(endpoints b edge).2.2]
  simp only [pattern,place,gasWaves,solidWaves,weighted,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,h₁,h₂,h₃,h₄,h₅,h₆,(endpoints b edge).1,hv]
  ring

theorem gas_margin (b : Branch) (s : ℝ) {X Y : ℝ} (h : X ≤ Y) :
    stretch (fluid (offset b) (lo b))*(Y-X) ≤
    place gasState (gasWaves b edge) s Y - place gasState (gasWaves b edge) s X := by
  have hp : 1 ≤ (lo b)^4 := one_le_pow₀ (lo_spec b).1.1.le
  have ha := stretch_spec air hp
  have hw := stretch_spec water hp
  have he : J air (lo b^4) = J water (lo b^4) :=
    (falling air).injOn ha.1 hw.1 (ha.2.trans hw.2.symm)
  have hk := mul_le_mul_of_nonpos_left (ramp_width h (point (gasShock b edge) s)).2
    (sub_nonpos.mpr hw.1.2)
  simp only [place,gasState,gasWaves,weighted,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,gasShock,gasContact,contact,reflected,fluid,stretch,J_base,he] at *
  linarith only [hk]

theorem fan_margin (b : Branch) (s : ℝ) {X Y : ℝ} (h : X ≤ Y) :
    (stretch (fluid (offset b) (hi b))-stretch (fluid (offset b) (lo b)))*(Y-X)
      ≤ expansion b s Y - expansion b s X := by
  have ht := (lo_spec b).1.2.le
  have hp : ∀ r ∈ Icc (lo b) (hi b), 0 < r :=
    fun _ hr => (zero_lt_one.trans (lo_spec b).1.1).trans_le hr.1
  have hc (X : ℝ) : IntervalIntegrable (fun r => -2/r^3 * ramp X (edge+soundRay r*s))
      volume (lo b) (hi b) := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    intro r hr
    have := hp r hr
    apply ContinuousAt.continuousWithinAt
    unfold soundRay ramp
    fun_prop (disch := positivity)
  have hi' : IntervalIntegrable (fun r => -2/r^3 * (Y-X)) volume (lo b) (hi b) := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    intro r hr
    have := hp r hr
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [← fan_total,← intervalIntegral.integral_mul_const,expansion,expansion,
    ← intervalIntegral.integral_sub (hc Y) (hc X)]
  apply intervalIntegral.integral_mono_on ht hi' ((hc Y).sub (hc X))
  intro r hr
  rw [← mul_sub]
  exact mul_le_mul_of_nonpos_left (ramp_width h _).2
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_pos (hp r hr) 3).le)

theorem monotone_after (b : Branch) {s : ℝ} (hs : s ∈ Icc 0 (1-hit b)) :
    StrictMono (newPlace b s) := by
  intro X Y h
  have hm := increasing (connected_after b edge).2 (transmitted_order b hs).2.2 h
  unfold place at hm
  have h₁ := gas_margin b s h.le
  have h₂ := fan_margin b s h.le
  unfold expansion at h₂
  unfold newPlace
  linarith only [hm,h₁,h₂]

def trajectory (b : Branch) (t : ℝ) :=
  if t ≤ hit b then place gasState (pattern b edge) t else newPlace b (t-hit b)

theorem no_collision (b : Branch) (V : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Function.Injective (layered (trajectory b t) V t) := by
  apply layered_injective
  unfold trajectory
  split
  · next h => exact (previous b ⟨ht.1,h⟩).2.1
  · exact monotone_after b ⟨by linarith,by linarith only [ht.2]⟩

theorem material_surface (b : Branch) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    trajectory b t edge = surfaceAt b t := by
  rw [← surface_reconstruction b ht]
  simp only [trajectory,surfacePath,ite_apply]

end Kasumi.Release
end
#print axioms Kasumi.Release.fan_total
#print axioms Kasumi.Release.reconnect
#print axioms Kasumi.Release.gas_margin
#print axioms Kasumi.Release.fan_margin
#print axioms Kasumi.Release.monotone_after
#print axioms Kasumi.Release.no_collision
#print axioms Kasumi.Release.material_surface
