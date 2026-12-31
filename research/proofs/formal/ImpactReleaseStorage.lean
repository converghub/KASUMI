import ImpactReleaseGeometry

/-! Internal energy at the endpoints for an expanding reflection.
The fan is integrated in the similarity variable based at the reflection
event. Both moving plateaux contribute. The result equals the work of
physical pressure and is strictly negative for the released liquid. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge

/-- An arbitrary vertex and any body with the fan's caloric density.
The translated section also covers the instant of reflection. -/
theorem translated_storage_slice (a : Fluid) (u x t : ℝ) {q T : ℝ}
    (hq : -a.P < q) (hn : q < 0) (ht : t ≤ T) (B : Body)
    (h : ∀ z : X, z 0 = T →
      B.ρ z * B.e z = Fan.rho a u (Fan.xi x t z) * Fan.e a u (Fan.xi x t z)) :
    slice T (pos (left a u x t) T) (pos (right a u x t q) T)
      (test 1 (Channel.caloric.flow B)) = (T-t) * fanStorage a u q := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [left,right,path_start,path_start,slice_zero,sub_self,zero_mul]
  have hd := sub_pos.mpr ht
  have ho := add_le_add_left
    (mul_le_mul_of_nonneg_right (Fan.ordered a u hq hn).1.le hd.le) x
  let g := fun s => Fan.rho a u s * Fan.e a u s
  rw [left,right,path_pos,path_pos,slice_axial T ho B (fun y => g ((y-x)/(T-t)))]
  · rw [intervalIntegral.integral_comp_sub_right (fun y => g (y/(T-t))) x,
      add_sub_cancel_left,add_sub_cancel_left,intervalIntegral.integral_comp_div g hd.ne',
      smul_eq_mul,mul_div_cancel_right₀ _ hd.ne',mul_div_cancel_right₀ _ hd.ne']
    exact congrArg ((T-t) * ·) (fan_storage_integral a u hq hn)
  intro z hz
  rw [h z hz,Fan.xi,hz]

variable (d : Setup) {S : Stack} (w : Window S)

/-- Loss of upstream plateau, gain of the entire fan and gain of
downstream plateau per unit time after reflection. -/
def releaseRate (S : Stack) :=
  (S.water.rear S.load - S.water.v) * energyDensity S.water.post +
    fanStorage S.water.post S.water.v (S.water.delta S.load) +
    (S.speed - S.water.tip S.load) * energyDensity (S.water.out S.load)

variable (a : Fluid) (u : ℝ) {q s : ℝ}

/-- The second term accounts for the two plateau contributions when
the primitive is evaluated at the moving edges of the fan. -/
def workPrimitive (s : ℝ) :=
  fanPrimitive a u s + Fan.rho a u s * Fan.C a u s * Fan.e a u s

theorem work_primitive_deriv (hc : 0 < Fan.C a u s) :
    HasDerivAt (workPrimitive a u) (-(Fan.slope a * (Fan.P a u s - a.g.pInf))) s := by
  have hm : HasDerivAt (fun v => Fan.rho a u v * Fan.C a u v) (-Fan.rho a u s) s := by
    apply ((Fan.rho_deriv a u hc).mul (Fan.C_deriv a u s)).congr_deriv
    rw [div_mul_cancel₀ _ hc.ne',←Fan.slope_eq]
    ring
  apply ((fan_primitive_deriv a u hc).add (hm.mul (Fan.e_deriv a u hc))).congr_deriv
  rw [mul_div_cancel₀ _ (mul_pos (Fan.rho_pos a u hc) hc).ne']
  ring

theorem work_primitive_end (hq : -a.P < q) :
    (Fan.head a u - u) * energyDensity a + fanStorage a u q +
      (Fan.uStar a u q - Fan.tail a u q) * energyDensity (Fan.terminal a q hq) =
    workPrimitive a u (Fan.tail a u q) - workPrimitive a u (Fan.head a u) := by
  obtain ⟨hC,_,hr,hP⟩ := Fan.head_values a u
  obtain ⟨_,hr',hP'⟩ := Fan.tail_values a u hq
  rw [energyDensity,energyDensity,internal,internal,Fan.terminal_P]
  simp only [workPrimitive,fanPrimitive,fanStorage,Fan.e,hC,hr,hP,Fan.C_tail,hr',hP',
    Fan.terminal]
  unfold Fan.head Fan.tail
  ring

theorem work_primitive_integral (hq : -a.P < q) (hn : q < 0) :
    workPrimitive a u (Fan.tail a u q) - workPrimitive a u (Fan.head a u) =
      -(Fan.slope a * ∫ s in Fan.head a u..Fan.tail a u q, Fan.P a u s - a.g.pInf) := by
  have hc : ∀ s ∈ Set.uIcc (Fan.head a u) (Fan.tail a u q), 0 < Fan.C a u s := by
    rw [Set.uIcc_of_le (Fan.ordered a u hq hn).1.le]
    exact fun _ hs => Fan.C_pos a u hq hs.2
  have hi : ContinuousOn (fun s => -(Fan.slope a * (Fan.P a u s - a.g.pInf)))
      (Set.uIcc (Fan.head a u) (Fan.tail a u q)) := by
    intro s hs
    exact (continuousAt_const.mul
      (Fan.pressure_deriv a u (hc s hs)).continuousAt).neg.continuousWithinAt
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs =>
      work_primitive_deriv a u (hc s hs)) hi.intervalIntegrable]

/-- The signed energy rate is the integral of pressure work per unit
time in similarity coordinates. No specific energy offset remains. -/
theorem release_rate_integral (hn : Expanding S) :
    releaseRate S = -(Fan.slope S.water.post *
      ∫ s in Fan.head S.water.post S.water.v..Fan.tail S.water.post S.water.v (S.water.delta S.load),
        Fan.P S.water.post S.water.v s - S.water.post.g.pInf) := by
  unfold Expanding at hn
  rw [releaseRate,S.water.rear_fan S.load hn,Stack.speed,S.water.speed_fan S.load hn.le,
    Incident.tip,if_pos hn,Incident.out,dif_pos hn,work_primitive_end,
    work_primitive_integral _ _ (S.water.range S.load) hn]

theorem fan_pressure_lower (hq : -a.P < q) (hs : s ≤ Fan.tail a u q) :
    a.p + q ≤ Fan.P a u s - a.g.pInf := by
  have hm : Fan.P a u (Fan.tail a u q) ≤ Fan.P a u s := by
    apply mul_le_mul_of_nonneg_left _ a.P_pos.le
    exact Real.rpow_le_rpow (Fan.ratio_pos a u (Fan.C_pos a u hq le_rfl)).le
      (div_le_div_of_nonneg_right ((Fan.C_decreasing a u).antitone hs) a.c_pos.le)
      (div_pos (mul_pos (by norm_num) (zero_lt_one.trans a.g.exponent))
        (sub_pos.mpr a.g.exponent)).le
  rw [(Fan.tail_values a u hq).2.2,Fluid.P] at hm
  linarith only [hm]

/-- The tail has pressure equal to solid base pressure plus impact
pressure. Every point in the reflected fan has at least this pressure. -/
theorem release_rate_negative (hn : Expanding S) : releaseRate S < 0 := by
  rw [release_rate_integral hn,neg_lt_zero]
  apply mul_pos (Fan.slope_pos _)
  have hq := S.water.range S.load
  have ho := (Fan.ordered _ S.water.v hq hn).1
  have hp : 0 < S.water.post.p + S.water.delta S.load := by
    change 0 < S.liquid.p + S.water.d + (S.impact - S.water.d)
    rw [S.solid_base]
    linarith only [S.solid.base,S.pressure_pos]
  apply intervalIntegral.integral_pos ho
  · intro s hs
    exact (Fan.pressure_deriv _ _ (Fan.C_pos _ _ hq hs.2)).continuousAt.continuousWithinAt
  · exact fun _ hs => hp.le.trans (fan_pressure_lower _ _ hq hs.2)
  exact ⟨_,⟨ho.le,le_rfl⟩,hp.trans_le (fan_pressure_lower _ _ hq le_rfl)⟩

def finalStorage :=
  4 * (-w.left * energyDensity S.gas.post + w.finish * gasEndRate S +
    waterMass S * internal S.water.post + (w.finish-S.arrive) * releaseRate S +
    steelMass w * (S.solid.e + rising d w.finish) +
    (w.finish-S.arrive) * (S.solid.p * S.speed))

def storage :=
  4 * (w.finish * gasEndRate S - w.start * gasStartRate S +
    S.arrive * S.liquid.input S.water.d +
    (w.finish-S.arrive) * (releaseRate S + S.solid.p * S.speed)) + solidTotal d w

theorem cell_storage (hn : Expanding S) (b i : Bool) {T : ℝ} (ht : S.arrive ≤ T) :
    (cell d S b i).sectionAt .caloric 1 T =
      (T-S.arrive) * fanStorage S.water.post S.water.v (S.water.delta S.load) := by
  rw [cell,Row.sectionAt,Row.volume,(positions hn).1,(positions hn).2]
  exact translated_storage_slice S.water.post S.water.v S.depth S.arrive
    (S.water.range S.load) hn ht _ (fun _ _ => rfl)

theorem storage_after (h : S.Oriented) (hn : Expanding S) (b i : Bool) :
    (after d w b i).sectionAt .caloric 1 w.finish = finalStorage d w / 4 := by
  rw [after,storage_join,storage_join,upstream,sheet,storage_join,sheet,gas_end_storage,
    cell_storage d hn b i w.late.le,downstream,sheet,sheet,storage_join,moving_storage d b i w h]
  simp only [sheet,Row.sectionAt,Row.volume,slice_wet,reverseLine,forward,aligned,path_pos,
    zero_add,sub_zero,finalStorage,releaseRate,energyDensity]
  linear_combination internal S.water.post * at_arrival S

theorem storage_identity (h : S.Oriented) (hn : Expanding S) :
    (four fun b i => (after d w b i).sectionAt .caloric (ones b) w.finish) -
    (four fun b i => (sheet d b i (waiting w)).sectionAt .caloric (ones b) w.start) =
      storage d w := by
  have he : (four fun b i => (after d w b i).sectionAt .caloric (ones b) w.finish) =
      finalStorage d w := by
    simp only [four,both,ones,storage_after d w h hn]
    ring
  change _ - (ledger d w).first = _
  rw [he,storage_first,finalStorage,firstStorage,front_storage,storage,solidTotal,elapsed,
    rising,rising]
  ring

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.translated_storage_slice
#print axioms Kasumi.Impact.Film.Release.work_primitive_deriv
#print axioms Kasumi.Impact.Film.Release.work_primitive_end
#print axioms Kasumi.Impact.Film.Release.work_primitive_integral
#print axioms Kasumi.Impact.Film.Release.release_rate_integral
#print axioms Kasumi.Impact.Film.Release.fan_pressure_lower
#print axioms Kasumi.Impact.Film.Release.release_rate_negative
#print axioms Kasumi.Impact.Film.Release.cell_storage
#print axioms Kasumi.Impact.Film.Release.storage_after
#print axioms Kasumi.Impact.Film.Release.storage_identity
