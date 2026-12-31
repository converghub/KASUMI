import ImpactCoarsePressure

/-! Weak-shock resolution. Compare the worst normal projection excess
per unit band volume with the irreversible heat per unit volume swept
by that same front. One is quadratic and the other is cubic in pressure
rise. This is a comparison of magnitudes, not a claim about a signed
change over a whole experiment. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Filter ShockEntropy Real
open scoped Topology

variable (a : Fluid) {d : ℝ}

def cubicWeight (d : ℝ) := coeff a.g.γ (a.τ d) / (3*a.P^3)
def lower (d : ℝ) := a.level d / (a.g.γ-1) * cubicWeight a d / (1+a.floorE d)
def upper (d : ℝ) := a.level d / (a.g.γ-1) * cubicWeight a 0

theorem tau_zero : a.τ 0 = 1 := by rw [Fluid.τ,add_zero,div_self a.P_pos.ne']

theorem cube_scaled (d : ℝ) : cube (a.τ d) = d^3 / (3*a.P^3) := by
  have hp := a.P_pos
  unfold cube Fluid.τ
  field_simp
  left
  ring

theorem weight_scaled (d : ℝ) :
    a.floorE d = d^3 * cubicWeight a d ∧ a.ceilE d = d^3 * cubicWeight a 0 := by
  rw [Fluid.floorE,Fluid.ceilE,cube_scaled,cubicWeight,cubicWeight,tau_zero]
  constructor <;> ring

theorem swept_sandwich (hd : 0 < d) :
    lower a d ≤ sweepHeat a d / d^3 ∧ sweepHeat a d / d^3 ≤ upper a d := by
  obtain ⟨hl,hu⟩ := a.cubic_enclosure hd.le
  have hs := a.s_pos hd.le
  have hg := sub_pos.mpr a.g.exponent
  have hp := a.P_pos
  have he := (a.entropy_bounds hd.le).1
  have hn : 0 < 1+a.floorE d := by positivity
  have hb := hu.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (a.scale_pos hd.le).le)
  rw [sweepHeat]
  constructor
  · apply le_trans _ (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hl hs.le)
      (pow_nonneg hd.le 3))
    apply le_of_eq
    unfold lower
    conv_rhs => rw [Fluid.scale,show a.floorE d / (1+a.floorE d) =
      d^3 * cubicWeight a d / (1+a.floorE d) from
        congrArg (fun u => u / (1+a.floorE d)) (weight_scaled a d).1]
    field_simp
    ring
  apply le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hb hs.le)
    (pow_nonneg hd.le 3))
  apply le_of_eq
  rw [Fluid.scale,(weight_scaled a d).2,upper]
  field_simp
  ring

theorem weight_cont : ContinuousAt (cubicWeight a) 0 := by
  have ht : ContinuousAt a.τ 0 := by unfold Fluid.τ; fun_prop
  obtain ⟨hx,hy,hz⟩ := factors a.g.exponent (a.τ_ge (le_refl 0))
  unfold cubicWeight coeff
  have ha : ContinuousAt (fun d => A a.g.γ (a.τ d)) 0 := by
    unfold A
    exact (continuousAt_const.mul ht).add continuousAt_const
  have hb : ContinuousAt (fun d => B a.g.γ (a.τ d)) 0 := by
    unfold B
    exact (continuousAt_const.mul ht).add continuousAt_const
  exact (continuousAt_const.div ((ht.mul ha).mul hb) (mul_pos (mul_pos hx hy) hz).ne').div_const _

theorem level_cont : ContinuousAt a.level 0 := by
  have hk : ContinuousAt a.K 0 := by unfold Fluid.K; fun_prop
  rw [show a.level = fun d => ((a.P+d)/a.K d)*(a.K d-d) from funext a.level_eq]
  exact ((continuousAt_const.add continuousAt_id).div hk (a.K_pos (le_refl 0)).ne').mul
    (hk.sub continuousAt_id)

theorem sweep_base :
    lower a 0 = (a.g.γ+1)/(12*a.A^2) ∧ upper a 0 = (a.g.γ+1)/(12*a.A^2) := by
  have hm : a.floorE 0 = 0 := by rw [(weight_scaled a 0).1]; norm_num
  have hl : a.level 0 = a.P := by
    rw [Fluid.level,add_zero,(a.at_zero).2.1,div_one]
  have hg := sub_pos.mpr a.g.exponent
  have hγ := zero_lt_one.trans a.g.exponent
  have hp := a.P_pos
  have he : upper a 0 = (a.g.γ+1)/(12*a.A^2) := by
    rw [upper,hl,cubicWeight,tau_zero,coeff,A,B,Fluid.A,
      show (a.g.γ+1)*1+(a.g.γ-1) = 2*a.g.γ by ring,
      show (a.g.γ-1)*1+(a.g.γ+1) = 2*a.g.γ by ring]
    field_simp
    ring
  exact ⟨by rw [lower,hm,add_zero,div_one]; exact he,he⟩

theorem physical_cubic :
    Tendsto (fun d => sweepHeat a d / d^3) (𝓝[>] 0) (𝓝 ((a.g.γ+1)/(12*a.A^2))) := by
  have hE : ContinuousAt a.floorE 0 := by
    rw [show a.floorE = fun d => d^3 * cubicWeight a d from funext fun d => (weight_scaled a d).1]
    exact (continuousAt_id.pow 3).mul (weight_cont a)
  have hs : 0 < 1+a.floorE 0 := add_pos_of_pos_of_nonneg zero_lt_one (a.entropy_bounds le_rfl).1
  have hl : ContinuousAt (lower a) 0 :=
    (((level_cont a).div_const _).mul (weight_cont a)).div (continuousAt_const.add hE) hs.ne'
  have hu : ContinuousAt (upper a) 0 :=
    ((level_cont a).div_const _).mul continuousAt_const
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), lower a d ≤ sweepHeat a d / d^3 ∧
      sweepHeat a d / d^3 ≤ upper a d := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact swept_sandwich a hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := lower a) (h := upper a) _ _ (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)
  · rw [←(sweep_base a).1]
    exact hl.continuousWithinAt.tendsto
  rw [←(sweep_base a).2]
  exact hu.continuousWithinAt.tendsto

theorem scaled_ratio :
    Tendsto (fun d => d * pressurePeak a d / sweepHeat a d) (𝓝[>] 0)
      (𝓝 (3*a.A/(2*(a.g.γ+1)))) := by
  have hp := a.A_pos
  have hg := zero_lt_one.trans a.g.exponent
  have he := (peak_quadratic a).div (physical_cubic a) (by positivity)
  rw [show 1/(8*a.A)/((a.g.γ+1)/(12*a.A^2)) = 3*a.A/(2*(a.g.γ+1)) by
    field_simp; ring] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  have hh : 0 < sweepHeat a d := div_pos (a.heat_pos hd') (a.s_pos hd'.le)
  field_simp
  ring

theorem dominance :
    Tendsto (fun d => pressurePeak a d / sweepHeat a d) (𝓝[>] 0) atTop := by
  have hp := a.A_pos
  have hg := zero_lt_one.trans a.g.exponent
  apply tendsto_atTop.2
  intro R
  have hl : Tendsto (fun x : ℝ => x*R) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using hid.mul_const R
  have hc := hl.eventually_lt (scaled_ratio a) (by positivity)
  filter_upwards [self_mem_nhdsWithin,hc] with d hd h
  apply le_of_lt
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ d from le_of_lt hd)
  rw [←mul_div_assoc]
  exact h

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.tau_zero
#print axioms Kasumi.Impact.Coarse.cube_scaled
#print axioms Kasumi.Impact.Coarse.weight_scaled
#print axioms Kasumi.Impact.Coarse.swept_sandwich
#print axioms Kasumi.Impact.Coarse.weight_cont
#print axioms Kasumi.Impact.Coarse.level_cont
#print axioms Kasumi.Impact.Coarse.sweep_base
#print axioms Kasumi.Impact.Coarse.physical_cubic
#print axioms Kasumi.Impact.Coarse.scaled_ratio
#print axioms Kasumi.Impact.Coarse.dominance
