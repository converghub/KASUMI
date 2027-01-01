import echo_inventory
import echo_rectangle

/-! Local normal energy balance. The shock contribution is the
dissipation integrated only while the front lies inside the interval. -/
noncomputable section
namespace Kasumi.Echo
open Set Filter MeasureTheory Kasumi.Bath

def shockRate (w : Signal) (t : ℝ) := dissipation (1/2) (w.a (foot w 1 t))

def materialE (w : Signal) (t x : ℝ) :=
  if x ≤ front w t then solidDensity w t x + (if 0 < x then offset^2/6 else 0) else 0

def energyRight (w : Signal) (t x : ℝ) :=
  let y := min x (front w t)
  normalE w (-y) t - offset^2/6 * max 0 y

theorem compressed_layer (w : Signal) (t x : ℝ) :
    transition (1/2) < offset + stress w t x ∧ offset + stress w t x ≤ 3/8 := by
  have ha := w.range (t-x)
  have hb := echo_range (w.range (foot w 2 (t+x)))
  unfold transition stress load offset inc ret
  constructor <;> norm_num <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem material_law (w : Signal) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    let e := shortening w t x
    materialP w t x = (if transition (1/2) < e then e - offset else e/4) ∧
    materialE w t x = (materialV w t x)^2/2 +
      (if transition (1/2) < e then highStored (1/2) e else e^2/8) := by
  by_cases hs : x ≤ front w t
  · have hh : transition (1/2) < stress w t x + offset := by
      rw [add_comm]
      exact (compressed_layer w t x).1
    simp only [shortening,materialP,materialV,materialE,if_pos hs,if_pos hx,if_pos hh,
      add_sub_cancel_right,true_and,← density_shift]
    rw [add_comm (stress w t x)]
    rfl
  · norm_num [shortening,materialP,materialV,materialE,hs,transition,offset]

theorem rate_formula (w : Signal) (t : ℝ) :
    shockRate w t = generation (w.a (foot w 1 t)) * (1/(1+w.a (foot w 1 t))) := by
  rw [shockRate,← fixed_loss (w.range _)]
  have h : 0 < w.a (foot w 1 t) := by linarith only [(w.range (foot w 1 t)).1]
  field_simp

theorem shock_rate_cont (w : Signal) : Continuous (shockRate w) := by
  have hn : Continuous (foot w 1) := foot_cont w one_pos.le
  simp_rw [show shockRate w = _ from funext (rate_formula w)]
  exact ((generation_cont w).comp hn).mul (continuous_const.div
    (continuous_const.add (w.cont.comp hn)) (fun t => by linarith only [(w.range (foot w 1 t)).1]))

theorem heat_rate_deriv (w : Signal) (t : ℝ) :
    HasDerivAt (shock w) (shockRate w t) t := by
  apply (moving_interval (generation_cont w) (hasDerivAt_const t (0:ℝ))
    (foot_deriv w one_pos.le t)).congr_deriv
  simp only [one_mul,mul_zero,sub_zero,rate_formula]

theorem varying_slice {F : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry F))
    {T X : ℝ → ℝ} (hT : Continuous T) (hX : Continuous X) :
    Continuous (fun z => ∫ s in (0:ℝ)..X z, F (T z) s) := by
  have hg : Continuous (Function.uncurry (fun z => F (T z))) :=
    h.comp ((hT.comp continuous_fst).prodMk continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg hX

theorem energy_right_cont (w : Signal) (T X : ℝ → ℝ) (hT : Continuous T) (hX : Continuous X) :
    Continuous (fun z => energyRight w (T z) (X z)) := by
  have hf : Continuous (front w) :=
    continuous_iff_continuousAt.mpr (fun t => (front_deriv w t).continuousAt)
  have hb : Continuous (Function.uncurry (solidDensity w)) :=
    (((local_cont w).1.pow 2).div_const _).add (((local_cont w).2.pow 2).div_const _)
  have hc : Continuous (Function.uncurry (fluidDensity w)) := by
    change Continuous (fun p : ℝ × ℝ => fluidDensity w p.1 p.2)
    simp only [density_shift]
    exact hb.add continuous_const
  have hy := hX.min (hf.comp hT)
  have ht := varying_slice hc hT (hf.comp hT)
  have hx := varying_slice hb hT hy
  unfold energyRight
  simp only [normal_inventory,neg_neg,intervalIntegral.integral_symm (a := (0:ℝ))]
  exact (hx.neg.add ht).sub (continuous_const.mul (continuous_const.max hy))

theorem empty_energy (w : Signal) {t x : ℝ} (ht : 0 ≤ t) (hx : front w t ≤ x) :
    energyRight w t x = 0 := by
  simp [energyRight,min_eq_right hx,max_eq_right (front_nonnegative w ht),normalE,
    incident_front,← sub_eq_add_neg]

theorem physical_space (w : Signal) {t x : ℝ} (ht : 0 ≤ t)
    (hx : x ≠ 0) (hc : x ≠ front w t) :
    HasDerivAt (fun y => -energyRight w t y) (materialE w t x) x := by
  rcases lt_or_gt_of_ne hc with h|h
  · have hi := moving_interval (solid_density_cont w t) (hasDerivAt_id' x)
      (hasDerivAt_const x (0:ℝ))
    have hm : HasDerivAt (fun y => max 0 y) (if 0 < x then (1:ℝ) else 0) x := by
      rcases lt_or_gt_of_ne hx with h₀|h₀
      · rw [if_neg (not_lt.mpr h₀.le)]
        apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds h₀] with y hy
        exact max_eq_left (le_of_lt hy)
      · rw [if_pos h₀]
        apply (hasDerivAt_id' x).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds h₀] with y hy
        exact max_eq_right (le_of_lt hy)
    have hd := ((hi.add_const (∫ s in (0:ℝ)..front w t, fluidDensity w t s)).sub
      (hm.const_mul (offset^2/6))).neg
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [materialE,if_pos h.le]
      split <;> ring
    · filter_upwards [Iio_mem_nhds h] with y hy
      simp only [energyRight,min_eq_left (le_of_lt (show y < front w t from hy)),normal_inventory,neg_neg]
  · rw [materialE,if_neg (not_le.mpr h)]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact neg_eq_zero.mpr (empty_energy w ht (le_of_lt hy))

def workPast (w : Signal) (t x : ℝ) :=
  if x ≤ front w t then flux w (-x) t - shockRate w t else 0

theorem physical_time (w : Signal) {t x : ℝ} (ht : 0 < t) (hc : front w t ≠ x) :
    HasDerivAt (fun z => energyRight w z x) (workPast w t x) t := by
  rcases lt_or_gt_of_ne hc with h|h
  · rw [workPast,if_neg (not_le.mpr h)]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht,(front_deriv w t).continuousAt.eventually
      (Iio_mem_nhds h)] with z hz hy
    exact empty_energy w (le_of_lt hz) (le_of_lt hy)
  · rw [workPast,if_pos h.le]
    apply (((normal_rate w (-x) t).sub (heat_rate_deriv w t)).sub_const
      (offset^2/6*max 0 x)).congr_of_eventuallyEq
    filter_upwards [(front_deriv w t).continuousAt.eventually (Ioi_mem_nhds h)] with z hz
    simp only [energyRight,min_eq_left (le_of_lt (show x < front w z from hz)),add_sub_cancel_right]

theorem space_energy (w : Signal) {t x y : ℝ} (ht : 0 ≤ t) (hxy : x ≤ y) :
    (∫ z in x..y, materialE w t z) = energyRight w t x - energyRight w t y := by
  have hd : IntervalIntegrable (fun z : ℝ => if 0 < z then offset^2/6 else 0) volume x y :=
    behind_integrable (f := fun _ => offset^2/6) intervalIntegrable_const measurableSet_Ioi
  have hi : IntervalIntegrable (materialE w t) volume x y :=
    behind_integrable (((solid_density_cont w t).intervalIntegrable _ _).add hd) measurableSet_Iic
  have hc : Continuous (fun z => energyRight w t z) :=
    energy_right_cont w (fun _ => t) (fun z => z) continuous_const continuous_id
  have hS : ({0,front w t} : Set ℝ).Finite := (finite_singleton _).insert _
  rw [show energyRight w t x - energyRight w t y =
    -energyRight w t y - -energyRight w t x by ring]
  refine finite_cut (F := fun z => -energyRight w t z) hxy hc.neg.continuousOn hi hS ?_
  intro z _ hz
  exact physical_space w ht (fun h => hz (mem_insert_iff.mpr (Or.inl h)))
    (fun h => hz (mem_insert_iff.mpr (Or.inr h)))

theorem past_integrable (w : Signal) (s t x : ℝ) :
    IntervalIntegrable (fun r => workPast w r x) volume s t ∧
    IntervalIntegrable (fun r => materialP w r x * materialV w r x) volume s t := by
  have hf : Continuous (front w) :=
    continuous_iff_continuousAt.mpr (fun r => (front_deriv w r).continuousAt)
  have hm : MeasurableSet {r | x ≤ front w r} := (isClosed_le continuous_const hf).measurableSet
  refine ⟨behind_integrable (((flux_continuous w (-x)).sub (shock_rate_cont w)).intervalIntegrable
    _ _) hm,?_⟩
  have he : (fun r => materialP w r x * materialV w r x) =
      (fun r => if x ≤ front w r then flux w (-x) r else 0) := by
    funext r
    unfold materialP materialV flux
    split <;> simp
  rw [he]
  exact behind_integrable ((flux_continuous w (-x)).intervalIntegrable s t) hm

theorem time_energy (w : Signal) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    (∫ r in s..t, workPast w r x) = energyRight w t x - energyRight w s x := by
  have hc : Continuous (fun r => energyRight w r x) :=
    energy_right_cont w (fun r => r) (fun _ => x) continuous_id continuous_const
  have hS : {r | front w r = x}.Finite := Set.Subsingleton.finite
    (fun _ ha _ hb => (front_increasing w).injective (Eq.trans ha (Eq.symm hb)))
  refine finite_cut hst hc.continuousOn (past_integrable w s t x).1 hS ?_
  intro z hz h
  exact physical_time w (hs.trans_lt hz.1) h

theorem cut_loss (w : Signal) {x y : ℝ} (hxy : x ≤ y) (r : ℝ) :
    workPast w r x - workPast w r y =
      - (materialP w r y * materialV w r y - materialP w r x * materialV w r x)
      - (if front w r ∈ Ico x y then shockRate w r else 0) := by
  unfold workPast materialP materialV flux
  by_cases hy : y ≤ front w r
  · simp only [if_pos hy,if_pos (hxy.trans hy),mem_Ico,not_lt.mpr hy,and_false,
      if_false,neg_neg]
    ring
  by_cases hx : x ≤ front w r
  · simp only [hx,if_neg hy,mem_Ico,lt_of_not_ge hy,and_self,if_true,neg_neg]
    ring
  · simp [hx,hy]

theorem rectangle_energy (w : Signal) {s t x y : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hxy : x ≤ y) :
    (∫ z in x..y, materialE w t z) - (∫ z in x..y, materialE w s z) +
      (∫ r in s..t, materialP w r y * materialV w r y - materialP w r x * materialV w r x) +
      (∫ r in s..t, if front w r ∈ Ico x y then dissipation (1/2) (w.a (foot w 1 r)) else 0) = 0 := by
  obtain ⟨hx,ha⟩ := past_integrable w s t x
  obtain ⟨hy,hb⟩ := past_integrable w s t y
  have hf : Continuous (front w) :=
    continuous_iff_continuousAt.mpr (fun r => (front_deriv w r).continuousAt)
  have hi : IntervalIntegrable
      (fun r => if front w r ∈ Ico x y then shockRate w r else 0) volume s t :=
    behind_integrable ((shock_rate_cont w).intervalIntegrable _ _)
      (hf.measurable measurableSet_Ico)
  have hneg : IntervalIntegrable (fun r =>
      -(materialP w r y * materialV w r y - materialP w r x * materialV w r x)) volume s t :=
    (hb.sub ha).neg
  have he := intervalIntegral.integral_congr (a := s) (b := t) (μ := volume)
    (fun r _ => cut_loss w hxy r)
  rw [intervalIntegral.integral_sub hx hy,time_energy w hs hst,time_energy w hs hst,
    intervalIntegral.integral_sub hneg hi,intervalIntegral.integral_neg] at he
  rw [space_energy w (hs.trans hst) hxy,space_energy w hs hxy]
  unfold shockRate at he
  linarith only [he]

end Kasumi.Echo
end
#print axioms Kasumi.Echo.compressed_layer
#print axioms Kasumi.Echo.material_law
#print axioms Kasumi.Echo.rate_formula
#print axioms Kasumi.Echo.shock_rate_cont
#print axioms Kasumi.Echo.heat_rate_deriv
#print axioms Kasumi.Echo.varying_slice
#print axioms Kasumi.Echo.energy_right_cont
#print axioms Kasumi.Echo.empty_energy
#print axioms Kasumi.Echo.physical_space
#print axioms Kasumi.Echo.physical_time
#print axioms Kasumi.Echo.space_energy
#print axioms Kasumi.Echo.past_integrable
#print axioms Kasumi.Echo.time_energy
#print axioms Kasumi.Echo.cut_loss
#print axioms Kasumi.Echo.rectangle_energy
