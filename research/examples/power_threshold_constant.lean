import power_threshold_long

/-! A single isolated root of a degree-seven polynomial determines both the
leading coefficient and the limiting location of earlier maximizers.

For every B ≥ 1 the unique relevant root u is in (17/32, 35/64).
Theorem exact_sixth gives the rescaled noise limit directly as a rational
function of B and u. Theorem price_growth gives a quadratic lower bound
for the squared price near its minimizer. Every distinct earlier maximizer
at the noise limit lies within 64/T of sqrt ((1-u)/u) for T ≥ 32.
The statement covers every selection, without assuming uniqueness at
finite T. -/

noncomputable section
namespace Kasumi.Onset.Power
open Entropy Set Filter
open scoped Topology

variable {B R η d a m n t T : ℝ}

variable {u x y : ℝ}

section Septic

/-- Critical polynomial after the substitution u = 1/(1+t²). -/
def station (B u : ℝ) :=
  B*(B+1)*(-2048+4096*u-768*u^2+512*u^3) -
    640*u^2 + 768*u^3 + 88*u^4 - 112*u^5 - 5*u^6 + 6*u^7

def stationSlope (B u : ℝ) :=
  B*(B+1)*(4096-1536*u+1536*u^2) -
    1280*u + 2304*u^2 + 352*u^3 - 560*u^4 - 30*u^5 + 42*u^6

theorem station_deriv (B u : ℝ) : HasDerivAt (station B) (stationSlope B u) u := by
  have i := hasDerivAt_id' u
  have k := (((i.const_mul 4096).const_add (-2048) |>.sub
    ((i.pow 2).const_mul 768)).add ((i.pow 3).const_mul 512)).const_mul (B*(B+1))
  have l := ((k.sub ((i.pow 2).const_mul 640)).add ((i.pow 3).const_mul 768)).add
    ((i.pow 4).const_mul 88)
  have g := ((l.sub ((i.pow 5).const_mul 112)).sub ((i.pow 6).const_mul 5)).add
    ((i.pow 7).const_mul 6)
  convert g using 1
  unfold stationSlope
  ring

theorem station_steep (h : 1 ≤ B) :
    StrictMonoOn (fun x => station B x - 1000*(B*(B+1))*x) (Icc 0 1) := by
  have d := fun x => (station_deriv B x).sub ((hasDerivAt_id' x).const_mul (1000*(B*(B+1))))
  have c : Continuous (fun x => station B x - 1000*(B*(B+1))*x) :=
    continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) c.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(d x).deriv,stationSlope]
  have k : 1560 ≤ 4096-1536*x+1536*x^2-1000 := by linarith only [hx.2,sq_nonneg x]
  have m := mul_le_mul (product_base h) k (by norm_num) (by linarith only [product_base h])
  have p : x^4 ≤ 1 := by simpa using pow_le_pow_left₀ hx.1.le hx.2.le 4
  have q : x^5 ≤ 1 := by simpa using pow_le_pow_left₀ hx.1.le hx.2.le 5
  linarith only [m,p,q,hx.2,sq_nonneg x,pow_nonneg hx.1.le 3,pow_nonneg hx.1.le 6]

theorem station_up (h : 1 ≤ B) : StrictMonoOn (station B) (Icc 0 1) := by
  intro x hx y hy hxy
  have p := one_pos.trans_le h
  have k := station_steep h hx hy hxy
  dsimp only at k
  linarith only [k,mul_lt_mul_of_pos_left hxy (show 0 < 1000*(B*(B+1)) by positivity)]

theorem station_left (h : 1 ≤ B) : station B (17/32) < 0 := by
  unfold station
  linarith only [product_base h]

theorem station_right (h : 1 ≤ B) : 0 < station B (35/64) := by
  unfold station
  linarith only [product_base h]

theorem station_root (h : 1 ≤ B) :
    ∃! u ∈ Ioo (17/32:ℝ) (35/64), station B u = 0 := by
  have c : Continuous (station B) := continuous_iff_continuousAt.mpr
    fun x => (station_deriv B x).continuousAt
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (show (17:ℝ)/32 ≤ 35/64 by norm_num)
    c.continuousOn (show 0 ∈ _ from ⟨(station_left h).le,(station_right h).le⟩)
  have a : 17/32 < u := hu.1.lt_of_ne fun e => (station_left h).ne
    ((congrArg (station B) e).trans he)
  have b : u < 35/64 := hu.2.lt_of_ne fun e => (station_right h).ne
    (he.symm.trans (congrArg (station B) e))
  refine ⟨u,⟨⟨a,b⟩,he⟩,fun z hz => ?_⟩
  apply (station_up h).injOn _ _ (hz.2.trans he.symm)
  · exact ⟨by linarith only [hz.1.1],by linarith only [hz.1.2]⟩
  exact ⟨by linarith only [a],by linarith only [b]⟩

end Septic

section Ratio

def ridge (u : ℝ) := 8-u^2

def sectionArea (u : ℝ) := u*(1-u)

def sectionWeight (B u : ℝ) := 256*B*(B+1)+16*u^2-u^4

def shape (B u : ℝ) := (ridge u)^2 / (sectionArea u * (sectionWeight B u)^2)

theorem ridge_pos (hu : u ∈ Ioo (0:ℝ) 1) : 0 < ridge u := by
  unfold ridge
  linarith only [pow_le_pow_left₀ hu.1.le hu.2.le 2]

theorem area_pos (hu : u ∈ Ioo (0:ℝ) 1) : 0 < sectionArea u :=
  mul_pos hu.1 (sub_pos.mpr hu.2)

theorem sectionWeight_pos (h : 1 ≤ B) (hu : u ∈ Ioo (0:ℝ) 1) : 0 < sectionWeight B u := by
  unfold sectionWeight
  linarith only [pow_le_pow_left₀ hu.1.le hu.2.le 4,product_base h,sq_nonneg u]

theorem shape_deriv (h : 1 ≤ B) (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (shape B)
      ((ridge u * sectionWeight B u * station B u)/(sectionArea u * (sectionWeight B u)^2)^2) u := by
  have i := hasDerivAt_id' u
  have f := ((i.pow 2).const_sub 8).pow 2
  have g := i.mul (i.const_sub 1)
  have j := (((i.pow 2).const_mul 16).const_add (256*B*(B+1))).sub (i.pow 4)
  have z := mul_pos (area_pos hu) (pow_pos (sectionWeight_pos h hu) 2)
  have k := f.div (g.mul (j.pow 2)) z.ne'
  convert k using 1
  unfold ridge sectionArea sectionWeight station
  ring

end Ratio

section Gain

def multiplier (B x : ℝ) :=
  (32*B*(B+1))^2 * ridge x / (sectionArea x)^2 / (sectionWeight B x)^3

def adjustedShape (B u x : ℝ) :=
  (32*B*(B+1))^2 * shape B x - (x-u)^2

theorem multiplier_pos (h : 1 ≤ B) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < multiplier B x := by
  have p := one_pos.trans_le h
  have a := area_pos hx
  have b := sectionWeight_pos h hx
  have r := ridge_pos hx
  unfold multiplier
  positivity

theorem multiplier_lower (h : 1 ≤ B) (hx : x ∈ Ioo (0:ℝ) 1) :
    2 ≤ multiplier B x * (1000*(B*(B+1))) := by
  have p := one_pos.trans_le h
  have a := area_pos hx
  have b := sectionWeight_pos h hx
  have r : 7 ≤ ridge x := by
    unfold ridge
    linarith only [pow_le_pow_left₀ hx.1.le hx.2.le 2]
  have d : sectionArea x ≤ 1/4 := by
    unfold sectionArea
    linarith only [sq_nonneg (x-1/2)]
  have g : sectionWeight B x ≤ 300*(B*(B+1)) := by
    unfold sectionWeight
    linarith only [pow_le_pow_left₀ hx.1.le hx.2.le 2,product_base h,sq_nonneg (x^2)]
  have k := mul_le_mul (pow_le_pow_left₀ a.le d 2) (pow_le_pow_left₀ b.le g 3)
    (pow_pos b 3).le (by norm_num)
  have z : 0 < (B*(B+1))^3 := by positivity
  rw [multiplier,div_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [k,z,mul_le_mul_of_nonneg_left r z.le]

theorem adjusted_deriv (h : 1 ≤ B) (hx : x ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    HasDerivAt (adjustedShape B u) (multiplier B x * station B x - 2*(x-u)) x := by
  have f := (shape_deriv h hx).const_mul ((32*B*(B+1))^2)
  have k := f.sub (((hasDerivAt_id' x).sub_const u).pow 2)
  convert k using 1
  have a := area_pos hx
  have b := sectionWeight_pos h hx
  unfold multiplier
  field_simp
  ring

theorem adjusted_down (h : 1 ≤ B) (hu : u ∈ Ioo (0:ℝ) 1) (hz : station B u = 0) :
    StrictAntiOn (adjustedShape B u) (Ioc 0 u) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun x hx =>
    (adjusted_deriv h ⟨hx.1,hx.2.trans_lt hu.2⟩ u).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioc] at hx
  have s : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans hu.2⟩
  have a := (station_steep h) (Ioo_subset_Icc_self s) (Ioo_subset_Icc_self hu) hx.2
  simp only [hz] at a
  rw [(adjusted_deriv h s u).deriv]
  linarith only [mul_lt_mul_of_pos_left a (multiplier_pos h s),
    mul_le_mul_of_nonneg_right (multiplier_lower h s) (sub_nonneg.mpr hx.2.le)]

theorem adjusted_up (h : 1 ≤ B) (hu : u ∈ Ioo (0:ℝ) 1) (hz : station B u = 0) :
    StrictMonoOn (adjustedShape B u) (Ico u 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun x hx =>
    (adjusted_deriv h ⟨hu.1.trans_le hx.1,hx.2⟩ u).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ico] at hx
  have s : x ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans hx.1,hx.2⟩
  have a := (station_steep h) (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self s) hx.1
  simp only [hz] at a
  rw [(adjusted_deriv h s u).deriv]
  linarith only [mul_lt_mul_of_pos_left a (multiplier_pos h s),
    mul_le_mul_of_nonneg_right (multiplier_lower h s) (sub_nonneg.mpr hx.1.le)]

theorem shape_strict (h : 1 ≤ B) (hu : u ∈ Ioo (0:ℝ) 1) (hz : station B u = 0)
    (hx : x ∈ Ioo (0:ℝ) 1) (e : x ≠ u) : shape B u < shape B x := by
  have v : adjustedShape B u u < adjustedShape B u x := by
    rcases lt_or_gt_of_ne e with a|a
    · exact adjusted_down h hu hz ⟨hx.1,a.le⟩ ⟨hu.1,le_rfl⟩ a
    exact adjusted_up h hu hz ⟨le_rfl,hu.2⟩ ⟨a.le,hx.2⟩ a
  unfold adjustedShape at v
  have p := one_pos.trans_le h
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (32*B*(B+1))^2)
  linarith only [v,sq_nonneg (x-u)]

end Gain

section Opt

def phasePoint (t : ℝ) := 4 * tailClock t

def slopePrice (B t : ℝ) := budget t / stake B t

theorem phase_point (t : ℝ) : phasePoint t = 1/(1+t^2) := by
  rw [phasePoint,tail_formula]
  have p : 0 < 1+t^2 := by positivity
  field_simp

theorem phase_range (ht : 0 < t) : phasePoint t ∈ Ioo (0:ℝ) 1 := by
  rw [phase_point]
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith only [pow_pos ht 2])⟩

theorem phase_down : StrictAntiOn phasePoint (Ioi 0) := by
  intro u hu v _ e
  rw [phase_point,phase_point,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_lt_pow_left₀ e (mem_Ioi.mp hu).le (by decide : (2:ℕ) ≠ 0)]

theorem phase_area (t : ℝ) : sectionArea (phasePoint t) = (scaledRate t)^2/4 := by
  rw [sectionArea,phase_point,scaledRate]
  have p : 0 < 1+t^2 := by positivity
  field_simp
  ring

theorem phase_ridge (t : ℝ) : ridge (phasePoint t) = 4 * budget t := by
  unfold ridge phasePoint budget
  ring

theorem phase_weight (h : 1 ≤ B) (t : ℝ) :
    sectionWeight B (phasePoint t) = 256*B*(B+1)*(1+loss B (tailClock t)) := by
  have p := one_pos.trans_le h
  unfold sectionWeight phasePoint loss increment
  have q : 0 < B+1 := by positivity
  field_simp
  ring

theorem stake_pos (h : 1 ≤ B) (ht : 0 < t) : 0 < stake B t := by
  have p : 0 < scaledRate t := by unfold scaledRate;positivity
  exact mul_pos p (add_pos_of_pos_of_nonneg one_pos
    (loss_range h (Ioc_subset_Icc_self (tail_mem t))).1)

theorem price_pos (h : 1 ≤ B) (ht : 0 < t) : 0 < slopePrice B t :=
  div_pos (by linarith only [(budget_mem t).1]) (stake_pos h ht)

theorem phase_shape (h : 1 ≤ B) (ht : 0 < t) :
    (slopePrice B t)^2 = (32*B*(B+1))^2 * shape B (phasePoint t) := by
  have p := one_pos.trans_le h
  have s : 0 < scaledRate t := by unfold scaledRate;positivity
  have r := (loss_range h (Ioc_subset_Icc_self (tail_mem t))).1
  rw [slopePrice,stake,shape,phase_area,phase_ridge,phase_weight h]
  have a : 0 < B+1 := by positivity
  have b : 0 < 1+loss B (tailClock t) := by positivity
  field_simp
  ring

theorem price_least (h : 1 ≤ B) (ht : 0 < t)
    (hz : station B (phasePoint t) = 0) (hx : 0 < x) (he : x ≠ t) :
    slopePrice B t < slopePrice B x := by
  have v := phase_down.injOn.ne (mem_Ioi.mpr hx) (mem_Ioi.mpr ht) he
  have k := shape_strict h (phase_range ht) hz (phase_range hx) v
  have p := one_pos.trans_le h
  have z := mul_lt_mul_of_pos_left k (by positivity : 0 < (32*B*(B+1))^2)
  rw [← phase_shape h ht, ← phase_shape h hx] at z
  exact lt_of_not_ge fun e => (not_le.mpr z) (pow_le_pow_left₀ (price_pos h hx).le e 2)

theorem price_exact (h : 1 ≤ B) (ht : crest ≤ t)
    (hz : station B (phasePoint t) = 0) : longConstant B = slopePrice B t := by
  have p := crest_pos.trans_le ht
  refine ((le_div_iff₀ (stake_pos h p)).mpr ((long_greatest h).1.2 _ ht)).antisymm ?_
  refine (long_greatest h).2 ⟨(price_pos h p).le,fun x hx => ?_⟩
  have q := crest_pos.trans_le hx
  apply (le_div_iff₀ (stake_pos h q)).mp
  by_cases e : x=t
  · rw [e]
  exact (price_least h p hz q e).le

end Opt

section Explicit

def stationTime (u : ℝ) := Real.sqrt ((1-u)/u)

theorem station_time (hu : u ∈ Ioo (17/32:ℝ) (35/64)) :
    crest < stationTime u ∧ stationTime u < 1 ∧ phasePoint (stationTime u) = u ∧
      (stationTime u)^2 ∈ Ioo (29/35:ℝ) (15/17) := by
  have p : 0 < u := by linarith only [hu.1]
  have q : u < 1 := by linarith only [hu.2]
  have k : 0 < (1-u)/u := div_pos (sub_pos.mpr q) p
  have j : 0 < stationTime u := Real.sqrt_pos.mpr k
  have e : (stationTime u)^2 = (1-u)/u := Real.sq_sqrt k.le
  have i : (stationTime u)^2 ∈ Ioo (29/35:ℝ) (15/17) := by
    rw [e,mem_Ioo,lt_div_iff₀ p,div_lt_iff₀ p]
    constructor <;> linarith only [hu.1,hu.2]
  refine ⟨?_,?_,?_,i⟩
  · nlinarith only [j,crest_sq,i.1]
  · nlinarith only [i.2]
  rw [phase_point,e,div_eq_iff (by positivity)]
  field_simp

theorem unique_price (h : 1 ≤ B) :
    ∃! t : ℝ, 0 < t ∧ longConstant B = slopePrice B t := by
  obtain ⟨u,⟨hu,he⟩,_⟩ := station_root h
  obtain ⟨v,_,e,_⟩ := station_time hu
  rw [← e] at he
  have p := crest_pos.trans v
  have k := price_exact h v.le he
  refine ⟨stationTime u,⟨p,k⟩,fun x hx => ?_⟩
  exact of_not_not fun m => (price_least h p he hx.1 m).ne (k.symm.trans hx.2)

theorem septic_square (h : 1 ≤ B) (hu : u ∈ Ioo (17/32:ℝ) (35/64))
    (hz : station B u = 0) :
    (longConstant B)^2 = (32*B*(B+1))^2 * shape B u := by
  obtain ⟨v,_,e,_⟩ := station_time hu
  rw [← e] at hz
  rw [price_exact h v.le hz,phase_shape h (crest_pos.trans v),e]

theorem septic_formula (h : 1 ≤ B) (hu : u ∈ Ioo (17/32:ℝ) (35/64))
    (hz : station B u = 0) :
    longConstant B = 32*B*(B+1)*ridge u / (Real.sqrt (sectionArea u) * sectionWeight B u) := by
  have i : u ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  have p := one_pos.trans_le h
  have l : 0 < longConstant B := by linarith only [(long_range h).1]
  have a := area_pos i
  have b := sectionWeight_pos h i
  have r := ridge_pos i
  have g : 0 < 32*B*(B+1)*ridge u / (Real.sqrt (sectionArea u) * sectionWeight B u) := by positivity
  apply (sq_eq_sq₀ l.le g.le).mp
  rw [septic_square h hu hz,shape,div_pow,mul_pow (Real.sqrt _),Real.sq_sqrt a.le]
  ring

theorem exact_sixth (h : 1 ≤ B) (hu : u ∈ Ioo (17/32:ℝ) (35/64))
    (hz : station B u = 0) :
    Tendsto (fun T => T^6 * noiseLimit B T) atTop (𝓝 (128*B*(B+1)*shape B u)) := by
  have p := one_pos.trans_le h
  have k := sixth_limit h
  rw [septic_square h hu hz] at k
  convert k using 2
  have q : 0 < B+1 := by positivity
  field_simp
  ring

end Explicit

section Growth

theorem price_growth (h : 1 ≤ B) (hu : u ∈ Ioo (17/32:ℝ) (35/64))
    (hz : station B u = 0) (ht : 0 < t) :
    (longConstant B)^2 + (phasePoint t-u)^2 ≤ (slopePrice B t)^2 := by
  have s : u ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  have r := phase_range ht
  have a : adjustedShape B u u ≤ adjustedShape B u (phasePoint t) := by
    rcases le_total (phasePoint t) u with v|v
    · exact (adjusted_down h s hz).antitoneOn ⟨r.1,v⟩ ⟨s.1,le_rfl⟩ v
    exact (adjusted_up h s hz).monotoneOn ⟨le_rfl,s.2⟩ ⟨v,r.2⟩ v
  rw [septic_square h hu hz,phase_shape h ht]
  unfold adjustedShape at a
  linarith only [a]

end Growth

section Coexistence

/-- A distinct maximizer at the endpoint noise limit. -/
def tied (B T t : ℝ) :=
  t ∈ Ico 0 T ∧ cost B T (noiseLimit B T) t = cost B T (noiseLimit B T) T

theorem tied_exists (h : 1 ≤ B) (hT : 8 ≤ T) : ∃ t, tied B T t := by
  obtain ⟨t,ht,f⟩ := earlier_long h hT
  exact ⟨t,⟨crest_pos.le.trans ht.1,ht.2⟩,f⟩

theorem tied_crest (h : 1 ≤ B) (hl : 1 < T) (ht : tied B T t) : crest ≤ t := by
  have p := one_pos.trans hl
  have q := noise_positive h hl
  have x := (endpoint_positive h p q).trans_eq ht.2.symm
  have y := ht.1.1
  have g : 0 < gap B (clock T) (noiseLimit B T) (clock T-clock t) := by
    apply lt_of_not_ge
    intro e
    have j : 0 ≤ rate t := by unfold rate;positivity
    exact (not_le.mpr x) (mul_nonpos_of_nonneg_of_nonpos j e)
  have c := crest_small.trans hl
  have z : crest ∈ Icc (0:ℝ) T := ⟨crest_pos.le,c.le⟩
  apply le_of_not_gt
  intro a
  have v := gap_anti h (clock_box T) q.le (clock_lag z)
    (clock_lag (Ico_subset_Icc_self ht.1))
    (sub_le_sub_left (clock_strict.monotoneOn y crest_pos.le a.le) _)
  have r := rate_up ⟨y,a.le⟩ ⟨crest_pos.le,le_rfl⟩ a
  have f := (noise_greatest h hl).1.2 _ z
  exact (not_lt.mpr f) (ht.2.symm.trans_lt ((mul_lt_mul_of_pos_right r g).trans_le
    (mul_le_mul_of_nonneg_left v (rate_pos crest_pos).le)))

theorem tied_equation (h : 1 ≤ B) (hT : 32 ≤ T) (ht : tied B T t) :
    leading (clock T-clock t) =
      remainder (clock T-clock t) (scale T t) (cutoff B T) +
        scaledCutoff B T * strain B (clock T-clock t) (scale T t) (cutoff B T) (rate t) := by
  have hl : 1 < T := by linarith only [hT]
  have y := turn_small.trans_le hT
  have p := one_pos.trans_le h
  have i : t ∈ Icc crest T := ⟨tied_crest h hl ht, ht.1.2.le⟩
  have z : cutoff B T = gap B (clock T) (noiseLimit B T) 0 :=
    (signal_gap h ⟨cutoff_positive h hl,(cutoff_range h hl).2⟩).symm
  have k := (strict_cost h y (noise_positive h hl) (cutoff_bounds h hl) z i).not.mp ht.2.not_lt
  have v := ((greatest h hl).1.2 y t i).antisymm (le_of_not_gt k)
  have g := (scale_range i).1
  rw [normalized_identity h i _ _ (scaled_eq B (one_pos.trans hl)),eq_comm,
    mul_eq_zero,or_iff_right (by positivity),sub_eq_zero] at v
  exact v

theorem tied_bound (h : 1 ≤ B) (hT : 32 ≤ T) (ht : tied B T t)
    (hs : rate t*(1-(scale T t)^2) ≤ (clock T-clock t)*(scaledRate t+x)) :
    budget t ≤ scaledCutoff B T * (stake B t+x) + 2*(1/T^2) := by
  have hl : 1 < T := by linarith only [hT]
  have i : t ∈ Icc crest T := ⟨tied_crest h hl ht,ht.1.2.le⟩
  have a := lag_range i
  have p := sub_pos.mpr (clock_strict ht.1.1 (one_pos.trans hl).le ht.1.2)
  have s := remainder_upper (Icc_subset_Icc_right (tail_mem t).2 a)
    (Ioc_subset_Icc_self (scale_range i))
    (Icc_subset_Icc_right (critical_decay hl) (cutoff_bounds h hl)) (time_error hT).2
  have j := strain_upper h i (cutoff B T) hs
  apply le_of_mul_le_mul_left _ p
  linarith only [leading_lower a,tied_equation h hT ht,s,
    mul_le_mul_of_nonneg_left j (scaled_pos h hl).le]

end Coexistence

section Location

theorem tied_core (h : 1 ≤ B) (hT : 32 ≤ T) (ht : tied B T t) :
    t ∈ Icc crest 4 := by
  have hl : 1 < T := by linarith only [hT]
  have k := tied_crest h hl ht
  have p := one_pos.trans hl
  have i : t ∈ Icc crest T := ⟨k,ht.1.2.le⟩
  have b := tied_bound h hT ht (secular i)
  refine ⟨k,le_of_not_gt fun e => ?_⟩
  have f : 6/T ≤ 3/16 := (div_le_iff₀ p).mpr (by linarith only [hT])
  have x : stake B t + 6/T ≤ 3/4 := by linarith only [stake_tail h e.le,f]
  linarith only [b,(budget_mem t).1,time_small hT,
    mul_le_mul_of_nonneg_left x (scaled_pos h hl).le,scaled_cap h hT]

theorem tied_budget (h : 1 ≤ B) (hT : 32 ≤ T) (ht : tied B T t) :
    budget t ≤ scaledCutoff B T * stake B t + 38*(1/T^2) := by
  have k := tied_bound h hT ht (secular_core hT (tied_core h hT ht))
  linarith only [k,mul_le_mul_of_nonneg_right (scaled_cap h hT) (time_error hT).1.le]

theorem tied_stake (h : 1 ≤ B) (hT : 32 ≤ T) (ht : tied B T t) : 5/6 ≤ stake B t := by
  have p := stake_pos h (crest_pos.trans_le (tied_core h hT ht).1)
  linarith only [(budget_mem t).1,tied_budget h hT ht,time_small hT,
    mul_le_mul_of_nonneg_right (scaled_cap h hT) p.le]

theorem tied_local (h : 1 ≤ B) (hT : 32 ≤ T) (ht : tied B T t) : t < 2 := by
  have p := crest_pos.trans_le (tied_core h hT ht).1
  refine lt_of_not_ge fun e => ?_
  have q : scaledRate t ≤ 4/5 := by
    rw [scaledRate,div_le_iff₀ (by positivity)]
    linarith only [e,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr e)]
  have s := mul_le_mul_of_nonneg_right q
    (add_nonneg zero_le_one (loss_range h (Ioc_subset_Icc_self (tail_mem t))).1)
  have k := tied_stake h hT ht
  unfold stake at k
  linarith only [k,s,(loss_range h (Ioc_subset_Icc_self (tail_mem t))).2]

theorem tied_price (h : 1 ≤ B) (hT : 32 ≤ T) (ht : tied B T t) :
    slopePrice B t ≤ longConstant B + 64*(1/T^2) := by
  have p := stake_pos h (crest_pos.trans_le (tied_core h hT ht).1)
  rw [slopePrice,div_le_iff₀ p]
  linarith only [tied_budget h hT ht,mul_le_mul_of_nonneg_right (scaled_upper h hT) p.le,
    mul_le_mul_of_nonneg_left (tied_stake h hT ht) (time_error hT).1.le,(time_error hT).1]

theorem tied_phase (h : 1 ≤ B) (hT : 32 ≤ T) (ht : tied B T t)
    (hu : u ∈ Ioo (17/32:ℝ) (35/64)) (hz : station B u = 0) :
    |phasePoint t - u| ≤ 16/T := by
  have p := crest_pos.trans_le (tied_core h hT ht).1
  have q : 0 < T := by linarith only [hT]
  have k := tied_price h hT ht
  have f : slopePrice B t + longConstant B ≤ 4 := by linarith only [k,time_small hT,(long_range h).2]
  have v : slopePrice B t - longConstant B ≤ 64*(1/T^2) := by linarith only [k]
  have g := mul_le_mul v f (add_nonneg (price_pos h p).le (by linarith only [(long_range h).1]))
    (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,div_pow]
  rw [show (16:ℝ)^2/T^2 = 256*(1/T^2) by ring]
  linarith only [g,price_growth h hu hz p]

end Location

section Arrival

theorem phase_inverse (ht : t ∈ Icc (0:ℝ) 2) (hx : x ∈ Icc (1/2:ℝ) 1) :
    |t-x| ≤ 4 * |phasePoint t - phasePoint x| := by
  have p : 0 < x := by linarith only [hx.1]
  have q : 0 < x+t := add_pos_of_pos_of_nonneg p ht.1
  have f : 0 < 1+t^2 := by positivity
  have g : 0 < 1+x^2 := by positivity
  have i : (phasePoint t - phasePoint x)*((1+t^2)*(1+x^2)) = (x-t)*(x+t) := by
    rw [phase_point,phase_point]
    field_simp
    ring
  have j := congrArg abs i
  rw [abs_mul,abs_mul (x-t),abs_of_pos q,abs_of_pos (mul_pos f g),abs_sub_comm x] at j
  have v : 1+t^2 ≤ 2*(x+t) := by
    linarith only [mul_le_mul_of_nonneg_left ht.2 ht.1,hx.1]
  have u : 1+x^2 ≤ 2 := by linarith only [pow_le_pow_left₀ p.le hx.2 2]
  apply le_of_mul_le_mul_right _ q
  rw [← j]
  have k := mul_le_mul v u g.le (by positivity)
  linarith only [mul_le_mul_of_nonneg_left k (abs_nonneg (phasePoint t-phasePoint x))]

/-- Every earlier maximizer at the exact noise limit obeys the same bound. -/
theorem tied_time (h : 1 ≤ B) (hT : 32 ≤ T) (ht : tied B T t)
    (hu : u ∈ Ioo (17/32:ℝ) (35/64)) (hz : station B u = 0) :
    |t - stationTime u| ≤ 64/T := by
  obtain ⟨v,w,j,k⟩ := station_time hu
  have r : 1/2 ≤ stationTime u := by nlinarith only [crest_pos,v,k.1]
  have f := phase_inverse ⟨ht.1.1,(tied_local h hT ht).le⟩ ⟨r,w.le⟩
  rw [j] at f
  exact f.trans ((mul_le_mul_of_nonneg_left (tied_phase h hT ht hu hz)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

theorem tied_limit (h : 1 ≤ B) (hu : u ∈ Ioo (17/32:ℝ) (35/64))
    (hz : station B u = 0) {f : ℝ → ℝ} (hf : ∀ᶠ T in atTop, tied B T (f T)) :
    Tendsto f atTop (𝓝 (stationTime u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_id.const_div_atTop (64:ℝ))
  filter_upwards [eventually_ge_atTop 32,hf] with T hT ht
  rw [Real.norm_eq_abs]
  exact tied_time h hT ht hu hz

end Arrival

end Kasumi.Onset.Power
end

#print axioms Kasumi.Onset.Power.station_deriv
#print axioms Kasumi.Onset.Power.station_steep
#print axioms Kasumi.Onset.Power.station_up
#print axioms Kasumi.Onset.Power.station_left
#print axioms Kasumi.Onset.Power.station_right
#print axioms Kasumi.Onset.Power.station_root
#print axioms Kasumi.Onset.Power.ridge_pos
#print axioms Kasumi.Onset.Power.area_pos
#print axioms Kasumi.Onset.Power.sectionWeight_pos
#print axioms Kasumi.Onset.Power.shape_deriv
#print axioms Kasumi.Onset.Power.multiplier_pos
#print axioms Kasumi.Onset.Power.multiplier_lower
#print axioms Kasumi.Onset.Power.adjusted_deriv
#print axioms Kasumi.Onset.Power.adjusted_down
#print axioms Kasumi.Onset.Power.adjusted_up
#print axioms Kasumi.Onset.Power.shape_strict
#print axioms Kasumi.Onset.Power.phase_point
#print axioms Kasumi.Onset.Power.phase_range
#print axioms Kasumi.Onset.Power.phase_down
#print axioms Kasumi.Onset.Power.phase_area
#print axioms Kasumi.Onset.Power.phase_ridge
#print axioms Kasumi.Onset.Power.phase_weight
#print axioms Kasumi.Onset.Power.stake_pos
#print axioms Kasumi.Onset.Power.price_pos
#print axioms Kasumi.Onset.Power.phase_shape
#print axioms Kasumi.Onset.Power.price_least
#print axioms Kasumi.Onset.Power.price_exact
#print axioms Kasumi.Onset.Power.station_time
#print axioms Kasumi.Onset.Power.unique_price
#print axioms Kasumi.Onset.Power.septic_square
#print axioms Kasumi.Onset.Power.septic_formula
#print axioms Kasumi.Onset.Power.exact_sixth
#print axioms Kasumi.Onset.Power.price_growth
#print axioms Kasumi.Onset.Power.tied_exists
#print axioms Kasumi.Onset.Power.tied_crest
#print axioms Kasumi.Onset.Power.tied_equation
#print axioms Kasumi.Onset.Power.tied_bound
#print axioms Kasumi.Onset.Power.tied_core
#print axioms Kasumi.Onset.Power.tied_budget
#print axioms Kasumi.Onset.Power.tied_stake
#print axioms Kasumi.Onset.Power.tied_local
#print axioms Kasumi.Onset.Power.tied_price
#print axioms Kasumi.Onset.Power.tied_phase
#print axioms Kasumi.Onset.Power.phase_inverse
#print axioms Kasumi.Onset.Power.tied_time
#print axioms Kasumi.Onset.Power.tied_limit
