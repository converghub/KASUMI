import transport_limit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Uniform sensitivity to small row residuals with exact initial
values and positive regularization. The infimum valid essential
radius on a material tube has a computable first-order coefficient
at zero residual. We give a closed formula and the singular limit
of this coefficient. The input fields may leave the active band. -/

noncomputable section
namespace Kasumi.TransportScale
open Set Coupled General

section Kernel

open TransportBound

variable {δ α t ε γ : ℝ}

def amplitude (t : ℝ) := t^2/(4*(1+t^2))

def mobility (δ t : ℝ) := 1/(δ+amplitude t)

def elapsed (δ t : ℝ) := ∫ u in (0:ℝ)..t, mobility δ u

def best (δ : ℝ) := (δ+1/8) * elapsed δ 1

theorem amplitude_nonneg (t : ℝ) : 0 ≤ amplitude t := by unfold amplitude; positivity

theorem amplitude_small (ht : t ∈ Icc (0:ℝ) 1) : amplitude t ≤ 1/8 := by
  have e : t^2 ≤ 1 := (pow_le_pow_left₀ ht.1 ht.2 2).trans_eq (one_pow _)
  rw [amplitude,div_le_iff₀ (by positivity)]
  linarith only [e]

theorem amplitude_cont : Continuous amplitude := by
  have g : Continuous (fun t : ℝ => t^2) := continuous_id.pow 2
  exact g.div (continuous_const.mul (continuous_const.add g)) (fun _ => ne_of_gt (by positivity))

theorem mobility_pos (hd : 0 < δ) (t : ℝ) : 0 < mobility δ t :=
  one_div_pos.mpr (add_pos_of_pos_of_nonneg hd (amplitude_nonneg _))

theorem mobility_cont (hd : 0 < δ) : Continuous (mobility δ) :=
  continuous_const.div (continuous_const.add amplitude_cont)
    (fun _ => (add_pos_of_pos_of_nonneg hd (amplitude_nonneg _)).ne')

theorem elapsed_rate (hd : 0 < δ) (t : ℝ) :
    HasDerivAt (elapsed δ) (mobility δ t) t := by
  have c := mobility_cont hd
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem elapsed_c1 (hd : 0 < δ) : ContDiff ℝ 1 (elapsed δ) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun s => (elapsed_rate hd s).differentiableAt,?_⟩
  rw [show deriv (elapsed δ) = mobility δ from funext fun s => (elapsed_rate hd s).deriv]
  exact mobility_cont hd

theorem elapsed_zero (δ : ℝ) : elapsed δ 0 = 0 := by simp [elapsed]

theorem elapsed_mono (hd : 0 < δ) : Monotone (elapsed δ) :=
  monotone_of_hasDerivAt_nonneg (elapsed_rate hd) (fun t => (mobility_pos hd t).le)

theorem elapsed_nonneg (hd : 0 < δ) (ht : 0 ≤ t) : 0 ≤ elapsed δ t :=
  (elapsed_zero _).symm.trans_le (elapsed_mono hd ht)

theorem elapsed_bound (hd : 0 < δ) (ht : t ∈ Icc (0:ℝ) 1) : elapsed δ t ≤ 1/δ := by
  apply le_trans (elapsed_mono hd ht.2)
  have h (s : ℝ) : mobility δ s ≤ 1/δ :=
    one_div_le_one_div_of_le hd (le_add_of_nonneg_right (amplitude_nonneg _))
  have k := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) zero_le_one
    ((mobility_cont hd).intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
    (fun s _ => h s)
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using k

theorem best_ge (hd : 0 < δ) : 1 ≤ best δ := by
  have h (s) (hs : s ∈ Icc (0:ℝ) 1) : 1/(δ+1/8) ≤ mobility δ s :=
    one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg hd (amplitude_nonneg _))
      (add_le_add le_rfl (amplitude_small hs))
  have k := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) zero_le_one
    (continuous_const.intervalIntegrable 0 1) ((mobility_cont hd).intervalIntegrable 0 1) h
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at k
  exact (div_le_iff₀' (by positivity)).mp k

theorem ratio (hd : 0 < δ) (ha : α ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (δ+α/8)*(δ+amplitude t) ≤ (δ+1/8)*(δ+α*amplitude t) := by
  linarith only [mul_nonneg hd.le
    (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr (amplitude_small ht)))]

end Kernel

section Closed

open TransportBound

variable {δ α t ε γ : ℝ}

def primitive (δ t : ℝ) :=
  let u := Real.sqrt δ
  let k := δ + 1/4
  let g := Real.sqrt k
  t/k + Real.arctan (t*(g/u))/(u*g)/(4*k)

theorem rational {u g : ℝ} (hu : 0 < u) (hg : 0 < g) (t : ℝ) :
    1/(1+(t*(g/u))^2) * (g/u) / (u*g) = 1/(u^2+g^2*t^2) := by
  field_simp
  ring

theorem mobility_split (hd : 0 < δ) (t : ℝ) :
    1/(δ+1/4) + (1/(δ+(δ+1/4)*t^2))/(4*(δ+1/4)) = mobility δ t := by
  unfold mobility amplitude
  field_simp
  ring

theorem primitive_rate (hd : 0 < δ) (t : ℝ) :
    HasDerivAt (primitive δ) (mobility δ t) t := by
  have h := Real.sqrt_pos.mpr hd
  have k : 0 < δ+1/4 := by positivity
  have d := hasDerivAt_id' t
  have e := (d.mul_const (Real.sqrt (δ+1/4)/Real.sqrt δ)).arctan
  refine ((d.div_const (δ+1/4)).add ((e.div_const
    (Real.sqrt δ * Real.sqrt (δ+1/4))).div_const (4*(δ+1/4)))).congr_deriv ?_
  rw [one_mul,rational h (Real.sqrt_pos.mpr k),Real.sq_sqrt hd.le, Real.sq_sqrt k.le]
  exact mobility_split hd t

theorem closed_form (hd : 0 < δ) (t : ℝ) : elapsed δ t = primitive δ t := by
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => primitive_rate hd s) ((mobility_cont hd).intervalIntegrable 0 t)
  simpa only [show primitive δ 0 = 0 by simp [primitive],sub_zero] using k

/-- Continuous representative at zero of the rescaled gain. -/
def scaled (δ : ℝ) :=
  let u := Real.sqrt δ
  let k := δ + 1/4
  let g := Real.sqrt k
  (δ+1/8) * (u/k + (Real.pi/2 - Real.arctan (u/g))/g/(4*k))

theorem rescale (hd : 0 < δ) : Real.sqrt δ * best δ = scaled δ := by
  have hu := Real.sqrt_pos.mpr hd
  have hg : 0 < Real.sqrt (δ+1/4) := by positivity
  rw [best,closed_form hd]
  unfold primitive scaled
  dsimp only
  rw [one_mul,← Real.arctan_inv_of_pos (div_pos hu hg),inv_div]
  field_simp
  ring

theorem scaled_zero : scaled 0 = Real.pi/8 := by
  have h : Real.sqrt (1/4) = 1/2 :=
    (show (1:ℝ)/4 = (1/2:ℝ)^2 by norm_num) ▸ Real.sqrt_sq (by norm_num)
  unfold scaled
  simp only [Real.sqrt_zero,zero_add,h,zero_div,Real.arctan_zero,sub_zero]
  ring

theorem scaled_regular : ContinuousAt scaled 0 := by
  have u : ContinuousAt (fun x : ℝ => Real.sqrt x) 0 := continuousAt_id.sqrt
  have d : ContinuousAt (fun x : ℝ => x+1/4) 0 := continuousAt_id.add continuousAt_const
  have h : (0:ℝ)+1/4 ≠ 0 := by norm_num
  have g : Real.sqrt ((0:ℝ)+1/4) ≠ 0 := by positivity
  have a := Real.continuous_arctan.continuousAt.comp (u.div d.sqrt g)
  exact (continuousAt_id.add continuousAt_const).mul
    ((u.div d h).add (((continuousAt_const.sub a).div d.sqrt g).div
      (continuousAt_const.mul d) (by norm_num)))

open Filter Topology

theorem asymptotic :
    Tendsto (fun δ => Real.sqrt δ * best δ) (𝓝[>] (0:ℝ)) (𝓝 (Real.pi/8)) := by
  rw [← scaled_zero]
  apply (tendsto_nhdsWithin_of_tendsto_nhds scaled_regular).congr'
  filter_upwards [self_mem_nhdsWithin] with δ hd using (rescale hd).symm

end Closed

section Slope

open TransportBound

variable {δ α t ε γ : ℝ}

theorem start_change {x y c : ℝ} (hc : 0 ≤ c) (hx : x ≤ c) (hy : y ≤ c) :
    |Evolve.start x - Evolve.start y| ≤ (2*c)*|x-y| := by
  have ma := max_le hx hc
  have mb := max_le hy hc
  have hn := add_nonneg (le_max_right x 0) (le_max_right y 0)
  rw [Evolve.start,Evolve.start,sq_sub_sq,abs_mul,abs_of_nonneg hn]
  exact mul_le_mul (by linarith only [ma,mb]) (abs_max_sub_max_le_abs x y 0) (abs_nonneg _)
    (mul_nonneg zero_le_two hc)

theorem lift_change {x y c : ℝ} (hd : 0 < δ) (hc : 0 ≤ c) (hx : x ≤ c) (hy : y ≤ c) :
    |lift δ x - lift δ y| ≤ 2*(δ+c)*|x-y| := by
  rw [lift,lift,add_sub_add_comm,← mul_sub]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_pos (show 0 < 2*δ by positivity)]
  linarith only [start_change hc hx hy]

theorem span_phase {a y m : ℝ} (hd : 0 < δ) (h : y ∈ span δ a m) :
    |phase δ y - a| ≤ m/(2*δ) := by
  have lo := (lift_strict hd).le_iff_le.mp (h.1.trans_eq (lift_phase hd _).symm)
  have hi := (lift_strict hd).le_iff_le.mp ((lift_phase hd _).trans_le h.2)
  have e := lift_phase hd m
  unfold lift Evolve.start at e
  have k : phase δ m ≤ m/(2*δ) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [e,sq_nonneg (max (phase δ m) 0)])
  exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi,k]⟩

theorem shape_lag (hd : 0 < δ) (hu : δ ≤ 1/4)
    {a y : ℝ} (ha : a ∈ Icc (0:ℝ) (1/4)) (he : phase δ y ≤ a) : Trigger.cut y = 1 := by
  have e := (lift_strict hd).monotone he
  rw [lift_phase hd] at e
  exact Trigger.cut_active ((e.trans (lift_small hu ha)).trans (by norm_num))

theorem slope_floor {a y : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ γ)
    (he : |phase δ y-a| ≤ γ*δ) :
    2*(1-γ)*(δ+a) ≤ TransportBound.slope δ (phase δ y) := by
  unfold TransportBound.slope
  linarith only [(abs_le.mp he).1,le_max_left (phase δ y) 0,mul_nonneg hg ha]

theorem rate_cap (hd : 0 < δ) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hg : γ ∈ Ico (0:ℝ) 1)
    {y r : ℝ} (he : |phase δ y - α*amplitude t| ≤ γ*δ) (hr : |r| ≤ ε) :
    2*(1-γ)*(δ+α/8) * |r / TransportBound.slope δ (phase δ y)| ≤
      ε*(δ+1/8) * mobility δ t := by
  rw [abs_div,abs_of_pos (slope_pos hd _),mobility,← mul_div_assoc,
    mul_one_div,div_le_div_iff₀ (slope_pos hd _) (add_pos_of_pos_of_nonneg hd (amplitude_nonneg _))]
  have hn := (abs_nonneg _).trans hr
  have h₀ := ha.1
  have h₁ := sub_pos.mpr hg.2
  have h₂ := amplitude_nonneg t
  have k := mul_le_mul_of_nonneg_left (ratio hd ha ht)
    (by positivity : 0 ≤ ε * (2*(1-γ)))
  have g := mul_le_mul_of_nonneg_left
    (slope_floor (mul_nonneg h₀ h₂) hg.1 he) (by positivity : 0 ≤ ε*(δ+1/8))
  have q := mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ 2*(1-γ)*(δ+α/8)*(δ+amplitude t))
  linarith only [k,g,q]

end Slope

section Path

open TransportBound

variable {δ α t ε γ : ℝ}

theorem sandwich {T : ℝ} (ht : T ∈ Icc (0:ℝ) 1)
    {z Z w W : ℝ → ℝ} (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt z (Z s) s)
    (hg : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt w (W s) s)
    (hz : z 0 = 0) (hw : w 0 = 0) (hn : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ w s)
    (h : ∀ s ∈ Icc (0:ℝ) 1, Z s ≤ W s)
    (k : ∀ s ∈ Icc (0:ℝ) 1, z s ≤ 0 → -W s ≤ Z s) :
    |z T| ≤ w T := by
  have i : Icc 0 T ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2
  have e : 0 ≤ w T - z T :=
    barrier (f := fun s => w s-z s) ht.1
      (fun s hs => (hg s (i hs)).sub (hf s (i hs)))
      (by simp [hw,hz]) (fun s hs _ => sub_nonneg.mpr (h s (i hs)))
  have f : 0 ≤ w T + z T := by
    refine barrier (f := fun s => w s+z s) ht.1
      (fun s hs => (hg s (i hs)).add (hf s (i hs)))
      (by simp [hw,hz]) ?_
    intro s hs l
    have j := i hs
    change w s + z s < 0 at l
    linarith only [k s j (by linarith only [l,hn s j])]
  exact abs_le.mpr ⟨by linarith only [f],sub_nonneg.mp e⟩

structure Path (δ α ε : ℝ) (a v y r : ℝ → ℝ) : Prop where
  reg : δ ∈ Ioc (0:ℝ) (1/4)
  level : α ∈ Icc (0:ℝ) 1
  clock : Clock 1 a v
  flow : Trace δ 1 v y r
  zero : y 0 = 0
  bound : ∀ t ∈ Icc (0:ℝ) 1, |r t| ≤ ε
  amp : ∀ t, a t = α * amplitude t

variable {a v y r : ℝ → ℝ}

namespace Path
variable (p : Path δ α ε a v y r)
include p

theorem error_nonneg : 0 ≤ ε :=
  (abs_nonneg _).trans (p.bound 0 (left_mem_Icc.mpr zero_le_one))

theorem rough (ht : t ∈ Icc (0:ℝ) 1) :
    |phase δ (y t)-a t| ≤ (t*ε)/(2*δ) := by
  have i : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2
  have g := p.clock
  have z : Clock t a v :=
    ⟨g.zero,fun s h => g.box s (i h),fun s h => g.speed s (i h),fun s h => g.da s (i h)⟩
  have b : Budget t y r (fun s => s*ε) (fun _ => ε) := by
    refine ⟨by simp [p.zero],?_,fun s h => p.bound s (i h)⟩
    intro s _
    simpa only [one_mul] using (hasDerivAt_id' s).mul_const ε
  exact span_phase p.reg.1 (bracket p.reg.1 p.reg.2 ht.1 z
    (fun s h => p.flow s (i h)) b)

theorem small_phase (he : ε ≤ 2*γ*δ^2) (ht : t ∈ Icc (0:ℝ) 1) :
    |phase δ (y t)-a t| ≤ γ*δ := by
  have d := p.reg.1
  exact (p.rough ht).trans ((div_le_iff₀ (by positivity)).mpr
    ((mul_le_of_le_one_left p.error_nonneg ht.2).trans (he.trans_eq (by ring))))

theorem weighted (hg : γ ∈ Ico (0:ℝ) 1)
    (he : ε ≤ 2*γ*δ^2) (ht : t ∈ Icc (0:ℝ) 1) :
    2*(1-γ)*(δ+α/8)*|phase δ (y t)-a t| ≤ ε*(δ+1/8)*elapsed δ t := by
  let k := 2*(1-γ)*(δ+α/8)
  let q := ε*(δ+1/8)
  have hd := p.reg.1
  have e := p.error_nonneg
  have hk : 0 < k := by
    have z := p.level.1
    have x := sub_pos.mpr hg.2
    unfold k
    positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have d (s) (hs : s ∈ Icc (0:ℝ) 1) :=
    ((phase_trace hd p.flow s hs).sub (p.clock.da s hs)).const_mul k
  have u (s) (_ : s ∈ Icc (0:ℝ) 1) := (elapsed_rate hd s).const_mul q
  have g (s) (hs : s ∈ Icc (0:ℝ) 1) :
      |k * (r s/TransportBound.slope δ (phase δ (y s)))| ≤ q * mobility δ s := by
    rw [abs_mul,abs_of_pos hk]
    have l := p.small_phase he hs
    rw [p.amp] at l
    exact rate_cap hd p.level hs hg l (p.bound s hs)
  rw [show 2*(1-γ)*(δ+α/8) = k by rfl,← abs_of_pos hk,← abs_mul]
  refine sandwich ht d u (by simp [p.zero,p.clock.zero,phase_zero])
    (by simp [elapsed_zero]) (fun s hs => mul_nonneg hq (elapsed_nonneg hd hs.1)) ?_ ?_
  · intro s hs
    have a := mul_le_of_le_one_right (p.clock.speed s hs) (Trigger.cut_bin (y s)).2
    linarith only [(abs_le.mp (g s hs)).2,mul_le_mul_of_nonneg_left a hk.le]
  intro s hs hn
  have a := sub_nonpos.mp (nonpos_of_mul_nonpos_right hn hk)
  rw [shape_lag hd p.reg.2 (p.clock.box s hs) a,mul_one,add_sub_cancel_left]
  exact (abs_le.mp (g s hs)).1

end Path

end Path

section ScaleUpper

open TransportBound

variable {δ α t ε γ : ℝ}

theorem variable_bound {a y : ℝ} (hd : 0 < δ) (ha : α ∈ Icc (0:ℝ) 1)
    (hg : 0 ≤ γ) (hc : a ≤ α/8) (he : |phase δ y - a| ≤ γ*δ) :
    |y - lift δ a| ≤ (1+γ)*(2*(δ+α/8))*|phase δ y-a| := by
  have n := ha.1
  have h := (abs_le.mp he).2
  have k : phase δ y ≤ α/8+γ*δ := by linarith only [hc,h]
  have g := lift_change hd (show 0 ≤ α/8+γ*δ by positivity) k
    (hc.trans (le_add_of_nonneg_right (by positivity)))
  rw [lift_phase hd] at g
  exact g.trans (mul_le_mul_of_nonneg_right (by linarith only [mul_nonneg hg n]) (abs_nonneg _))

variable {a v y r : ℝ → ℝ}

namespace Path
variable (p : Path δ α ε a v y r)
include p

theorem finite_bound (hg : γ ∈ Ico (0:ℝ) 1) (he : ε ≤ 2*γ*δ^2)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (1-γ)*|y t - lift δ (a t)| ≤ (1+γ)*best δ*ε := by
  have hc : a t ≤ α/8 := by
    rw [p.amp]
    linarith only [mul_le_mul_of_nonneg_left (amplitude_small ht) p.level.1]
  have g := mul_le_mul_of_nonneg_left (variable_bound p.reg.1 p.level hg.1 hc
    (p.small_phase he ht)) (sub_nonneg.mpr hg.2.le)
  have h := mul_le_mul_of_nonneg_left (p.weighted hg he ht)
    (add_nonneg zero_le_one hg.1)
  have n := p.error_nonneg
  have k := p.reg.1
  have l := hg.1
  have i := mul_le_mul_of_nonneg_left (elapsed_mono p.reg.1 ht.2)
    (by positivity : 0 ≤ (1+γ)*ε*(δ+1/8))
  unfold best
  linarith only [g,h,i]

end Path

def factor (δ γ : ℝ) := (1+γ)*best δ/(1-γ)

theorem factor_cont (δ : ℝ) : ContinuousAt (factor δ) 0 :=
  (((continuousAt_const.add continuousAt_id).mul continuousAt_const).div
    (continuousAt_const.sub continuousAt_id) (by norm_num))

theorem factor_zero (δ : ℝ) : factor δ 0 = best δ := by simp [factor]

theorem factor_bound {D : ℝ} (hg : γ < 1)
    (h : (1-γ)*D ≤ (1+γ)*best δ*ε) : D ≤ factor δ γ * ε := by
  rw [factor,div_mul_eq_mul_div,le_div_iff₀' (sub_pos.mpr hg)]
  exact h

end ScaleUpper

section OnTube

open TransportBound MeasureTheory

variable {b U Q δ ε γ θ : ℝ} {w : Scalar} {x : X}

def level (b U Q : ℝ) (x : X) := 4*Trigger.beta b U Q x

theorem level_range (b U Q : ℝ) (x : X) : level b U Q x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h,g⟩ := Trigger.beta_bounds b U Q x
  exact ⟨mul_nonneg (by norm_num) h,by unfold level; linarith only [g]⟩

theorem amp_level (b U Q : ℝ) (x : X) :
    Trigger.amp b U Q x = level b U Q x * amplitude (x 0) := by
  unfold Trigger.amp level amplitude
  field_simp
  ring

theorem line_path (b U Q : ℝ) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (hw : ContDiff ℝ 1 w)
    (hi : w (arc b U x 0) = 0)
    (he : ∀ t ∈ Icc (0:ℝ) 1, |defect b U Q δ w (arc b U x t)| ≤ ε) :
    Path δ (level b U Q x) ε (Trigger.amp b U Q ∘ arc b U x) (Trigger.speed b U Q ∘ arc b U x)
      (w ∘ arc b U x) (defect b U Q δ w ∘ arc b U x) := by
  refine ⟨hd,level_range _ _ _ _,arc_clock _ _ _ _ _,arc_trace _ _ _ _ _ hw _,hi,he,?_⟩
  intro t
  rw [Function.comp_apply,amp_level,arc_time,level,arc,Trigger.beta_along]
  rfl

theorem line_bound (b U Q : ℝ) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (hg : γ ∈ Ico (0:ℝ) 1) (hε : ε ≤ 2*γ*δ^2)
    (hw : ContDiff ℝ 1 w) (hi : w (arc b U x 0) = 0)
    (he : ∀ t ∈ Icc (0:ℝ) 1, |defect b U Q δ w (arc b U x t)| ≤ ε)
    (hx : x 0 ∈ Icc (0:ℝ) 1) :
    |w x - Trigger.path b U Q δ x| ≤ factor δ γ * ε := by
  have k := factor_bound hg.2 ((line_path b U Q hd hw hi he).finite_bound hg hε hx)
  simpa only [Function.comp_apply,arc_here,lift_amp] using k

variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

/-- Uniform bound from the tolerance on the original constituent rows. -/
def Control (p : Flow C E I) (l h : I) (b U Q δ ε R : ℝ) :=
  ∀ w : Scalar, ContDiff ℝ 1 w →
    (∀ z ∈ Trigger.tube b U Q, z 0 = 0 → w z = 0) →
    RowsOn (Carrier.shift p l h w (input b U Q δ w)) (Trigger.tube b U Q) ε →
    ∀ᵐ z ∂volume.restrict (Trigger.tube b U Q), |w z - Trigger.path b U Q δ z| ≤ R

theorem tube_upper (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (hg : γ ∈ Ico (0:ℝ) 1) (hε : ε ≤ 2*γ*δ^2) :
    Control p l h b U Q δ ε (factor δ γ * ε) := by
  intro w hw hi he
  have r := (tube_rows d hp hw (input b U Q δ w) (input_cont _ _ _ _ hw.continuous) hz).mp he
  filter_upwards [ae_restrict_mem (Trigger.tube_closed b U Q).measurableSet] with x hx
  exact line_bound b U Q hd hg hε hw
    (hi _ (TransportLimit.inside hx (left_mem_Icc.mpr zero_le_one)) (arc_time _ _ _ _))
    (fun _ h => r _ (TransportLimit.inside hx h)) hx.1

theorem slab_upper (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : p.geo.zone = univ) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (hg : γ ∈ Ico (0:ℝ) 1) (hε : ε ≤ 2*γ*δ^2)
    (hw : ContDiff ℝ 1 w) (hi : ∀ z : X, z 0 = 0 → w z = 0)
    (he : Carrier.Within (Carrier.shift p l h w (input b U Q δ w)) ε)
    (hx : x 0 ∈ Icc (0:ℝ) 1) :
    |w x - Trigger.path b U Q δ x| ≤ factor δ γ * ε := by
  have r := (Carrier.within_univ_iff d hp hw (input_cont _ _ _ _ hw.continuous) hz).mp he
  exact line_bound b U Q hd hg hε hw (hi _ (arc_time _ _ _ _)) (fun _ _ => r _) hx

end OnTube

section Response

open TransportBound MeasureTheory

variable {b U Q δ ε γ θ : ℝ} {w : Scalar} {x : X}

/-- A co-moving perturbation in the phase coordinate. The normalization
makes its growth maximal on the central trajectory. -/
def displaced (b U Q δ θ : ℝ) (x : X) :=
  Trigger.amp b U Q x + level b U Q x * θ * elapsed δ (x 0)

def probe (b U Q δ θ : ℝ) (x : X) := lift δ (displaced b U Q δ θ x)

theorem displaced_c1 (b U Q θ : ℝ) (hd : 0 < δ) :
    ContDiff ℝ 1 (displaced b U Q δ θ) :=
  (Trigger.amp_c1 b U Q).add (((contDiff_const.mul (Trigger.beta_c1 b U Q)).mul
    contDiff_const).mul ((elapsed_c1 hd).comp (contDiff_apply ℝ ℝ (0:Slot))))

theorem probe_c1 (b U Q θ : ℝ) (hd : 0 < δ) : ContDiff ℝ 1 (probe b U Q δ θ) :=
  (lift_c1 δ).comp (displaced_c1 b U Q θ hd)

theorem probe_zero (δ θ : ℝ) (hx : x 0 = 0 ∨ Trigger.wall b U Q x) :
    probe b U Q δ θ x = 0 := by
  rw [probe,displaced,Trigger.amp_trace b U Q hx]
  rcases hx with h|h
  · simp [h,elapsed_zero,lift_zero]
  simp [level,Trigger.beta_wall b U Q h,lift_zero]

theorem displaced_rate (b U Q θ : ℝ) (hd : 0 < δ) (x : X) :
    Carrier.rate b U (displaced b U Q δ θ) x =
      Trigger.speed b U Q x + level b U Q x * θ * mobility δ (x 0) := by
  have h := arc_value b U (displaced_c1 b U Q θ hd) x (x 0)
  have a := (arc_value b U (Trigger.amp_c1 b U Q) x (x 0)).add
    ((elapsed_rate hd (x 0)).const_mul (level b U Q x * θ))
  have e : displaced b U Q δ θ ∘ arc b U x =
      fun s => (Trigger.amp b U Q ∘ arc b U x) s + level b U Q x * θ * elapsed δ s := by
    funext s
    rw [Function.comp_apply,displaced,arc_time,Function.comp_apply,level,arc,Trigger.beta_along]
    rfl
  rw [e,arc_here] at h
  rw [arc_here,show Carrier.rate b U (Trigger.amp b U Q) x = Trigger.speed b U Q x from
    Trigger.amp_rate b U Q x] at a
  exact h.unique a

theorem displaced_range (b U Q : ℝ) (hd : 0 < δ) (hg : 0 ≤ θ)
    (hx : x 0 ∈ Icc (0:ℝ) 1) :
    0 ≤ displaced b U Q δ θ x ∧
    displaced b U Q δ θ x ≤ Trigger.amp b U Q x + θ/δ := by
  obtain ⟨n,k⟩ := level_range b U Q x
  have ha := (Trigger.amp_bounds b U Q x).1
  have he := elapsed_nonneg hd hx.1
  unfold displaced
  refine ⟨by positivity,add_le_add le_rfl ?_⟩
  exact (mul_le_mul (mul_le_of_le_one_left hg k) (elapsed_bound hd hx) he hg).trans_eq
    (mul_one_div _ _)

theorem displaced_small (b U Q : ℝ) (hd : 0 < δ)
    (hg : θ ∈ Icc (0:ℝ) (δ/8)) (hx : x 0 ∈ Icc (0:ℝ) 1) :
    displaced b U Q δ θ x ∈ Icc (0:ℝ) (1/4) := by
  obtain ⟨ha,hb⟩ := displaced_range b U Q hd hg.1 hx
  have e : θ/δ ≤ 1/8 := (div_le_iff₀ hd).mpr (by linarith only [hg.2])
  have u := mul_le_of_le_one_left (amplitude_nonneg (x 0)) (level_range b U Q x).2
  rw [amp_level] at hb
  exact ⟨ha,by linarith only [hb,u,e,amplitude_small hx]⟩

theorem probe_defect (b U Q : ℝ) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (hg : θ ∈ Icc (0:ℝ) (δ/8)) (hx : x 0 ∈ Icc (0:ℝ) 1) :
    defect b U Q δ (probe b U Q δ θ) x =
      2 * (δ + displaced b U Q δ θ x) * (level b U Q x * θ * mobility δ (x 0)) := by
  have h := arc_value b U (probe_c1 b U Q θ hd.1) x (x 0)
  have g := (lift_rate δ _).comp (x 0) (arc_value b U (displaced_c1 b U Q θ hd.1) x (x 0))
  rw [arc_here] at h
  rw [arc_here,displaced_rate b U Q θ hd.1] at g
  have q := displaced_small b U Q hd.1 hg hx
  have e := active_slope hd.1 ((lift_small hd.2 q).trans (by norm_num))
  rw [TransportBound.defect,Pi.sub_apply,h.unique g,input_eq,probe]
  simp only [Function.comp_apply,arc_here]
  rw [show 2 * Trigger.speed b U Q x * Trigger.shape δ (lift δ (displaced b U Q δ θ x)) =
    Trigger.speed b U Q x * (2 * Trigger.shape δ (lift δ (displaced b U Q δ θ x))) by ring,
    e,TransportBound.slope,max_eq_left q.1]
  ring

end Response

section Excitation

open TransportBound MeasureTheory

variable {b U Q δ ε γ θ : ℝ} {w : Scalar} {x : X}

theorem probe_error (b U Q : ℝ) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (hg : θ ∈ Icc (0:ℝ) (δ/8)) (hn : 0 ≤ γ) (hc : θ ≤ γ*δ^2)
    (hx : x 0 ∈ Icc (0:ℝ) 1) :
    |defect b U Q δ (probe b U Q δ θ) x| ≤ 2*(1+γ)*θ := by
  have hd' := hd.1
  have ht := hg.1
  have ha := amplitude_nonneg (x 0)
  obtain ⟨k,l⟩ := level_range b U Q x
  obtain ⟨u,v⟩ := displaced_range b U Q hd.1 hg.1 hx
  rw [amp_level] at v
  have e : θ/δ ≤ γ*δ := (div_le_iff₀ hd.1).mpr (hc.trans_eq (by ring))
  have hs : δ + displaced b U Q δ θ x ≤ (1+γ)*(δ+amplitude (x 0)) := by
    linarith only [e,v,mul_le_of_le_one_left ha l,mul_nonneg hn ha]
  have hm := mobility_pos hd.1 (x 0)
  rw [probe_defect b U Q hd hg hx,abs_of_nonneg (by positivity)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hs zero_le_two)
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht l) hm.le)
    (by positivity) (by positivity))
  rw [mobility]
  have d : 0 < δ+amplitude (x 0) := by positivity
  apply le_of_eq
  field_simp
  ring

theorem probe_peak (b U Q : ℝ) (hd : 0 < δ) (hg : 0 ≤ θ) :
    2*θ*best δ ≤ probe b U Q δ θ (Trigger.terminal U Q) -
      Trigger.path b U Q δ (Trigger.terminal U Q) := by
  have k := elapsed_nonneg hd zero_le_one
  rw [probe,displaced,level,Trigger.amp_center b U Q rfl rfl rfl rfl,
    Trigger.beta_center b U Q rfl rfl rfl rfl,show Trigger.terminal U Q 0 = 1 by rfl,
    lift_nonneg δ (by positivity),Trigger.path_center b U Q δ rfl rfl rfl rfl,best]
  linarith only [sq_nonneg (θ*elapsed δ 1)]

theorem calibration (hd : 0 < δ) (hg : 0 ≤ γ) (he : ε ∈ Icc (0:ℝ) (δ/4))
    (hc : ε ≤ 2*γ*δ^2) :
    ∃ θ ∈ Icc (0:ℝ) (δ/8), θ ≤ γ*δ^2 ∧ 2*(1+γ)*θ = ε := by
  have h := he.1
  have k : 0 < 2*(1+γ) := by positivity
  refine ⟨ε/(2*(1+γ)),⟨by positivity,(div_le_iff₀ k).mpr ?_⟩,(div_le_iff₀ k).mpr ?_,
    mul_div_cancel₀ _ k.ne'⟩
  · linarith only [he.2,mul_nonneg hd.le hg]
  linarith only [hc,sq_nonneg (γ*δ)]
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

theorem tube_lower (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (hg : 0 ≤ γ) (he : ε ∈ Icc (0:ℝ) (δ/4)) (hc : ε ≤ 2*γ*δ^2)
    {R : ℝ} (hr : Control p l h b U Q δ ε R) :
    best δ * ε ≤ (1+γ)*R := by
  obtain ⟨z,k,g,a⟩ := calibration hd.1 hg he hc
  have f := probe_c1 b U Q z hd.1
  have e : RowsOn (Carrier.shift p l h (probe b U Q δ z)
      (input b U Q δ (probe b U Q δ z))) (Trigger.tube b U Q) ε := by
    refine (tube_rows d hp f _ (input_cont _ _ _ _ f.continuous) hz).mpr ?_
    exact fun _ hx => (probe_error b U Q hd k hg g hx.1).trans_eq a
  have v := hr _ f (fun _ _ hx => probe_zero δ z (.inl hx)) e
  have c := (f.continuous.sub (Trigger.path_c1 b U Q δ).continuous).abs
  have q := (Trigger.tube_ae b U Q c R).mp v _ (Trigger.terminal_mem b U Q)
  rw [← a]
  linarith only [mul_le_mul_of_nonneg_left
    ((probe_peak b U Q hd.1 k.1).trans (abs_sub_le_iff.mp q).1) (add_nonneg zero_le_one hg)]

end Excitation

section Modulus

open TransportBound MeasureTheory

variable {b U Q δ ε γ θ : ℝ} {w : Scalar} {x : X}
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

open Filter Topology

/-- Infimum over uniform valid radii. Before using this quantity, the
two-sided estimate below proves the set nonempty and bounded below. -/
def price (p : Flow C E I) (l h : I) (b U Q δ ε : ℝ) :=
  sInf {R | Control p l h b U Q δ ε R}

theorem sandwich_price (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (hg : γ ∈ Ico (0:ℝ) 1) (he : ε ∈ Ioc (0:ℝ) (δ/4)) (hc : ε ≤ 2*γ*δ^2) :
    price p l h b U Q δ ε / ε ∈ Icc (best δ/(1+γ)) (factor δ γ) := by
  let s := {R | Control p l h b U Q δ ε R}
  have u : factor δ γ * ε ∈ s := tube_upper d hp hz hd hg hc
  have q : ∀ R ∈ s, best δ/(1+γ)*ε ≤ R := by
    intro R hR
    rw [div_mul_eq_mul_div,div_le_iff₀' (add_pos_of_pos_of_nonneg one_pos hg.1)]
    exact tube_lower d hp hz hd hg.1 ⟨he.1.le,he.2⟩ hc hR
  exact ⟨(le_div_iff₀ he.1).mpr (le_csInf ⟨_,u⟩ q),
    (div_le_iff₀ he.1).mpr (csInf_le ⟨_,q⟩ u)⟩

theorem optimal (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hd : δ ∈ Ioc (0:ℝ) (1/4)) :
    Tendsto (fun ε => price p l h b U Q δ ε / ε) (𝓝[>] (0:ℝ)) (𝓝 (best δ)) := by
  have dpos := hd.1
  let g := fun z : ℝ => z/(2*δ^2)
  have v : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa only [zero_div] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).div_const
        (2*δ^2)
  have e : ∀ᶠ z in 𝓝[>] (0:ℝ),
      price p l h b U Q δ z / z ∈ Icc (best δ/(1+g z)) (factor δ (g z)) := by
    filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < δ/4),
      v.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with z hn hu
    refine sandwich_price d hp hz hd
      ⟨div_nonneg hn.1.le (by positivity),hu⟩ hn ?_
    unfold g
    apply le_of_eq
    field_simp
    ring
  have k : ContinuousAt (fun z : ℝ => best δ/(1+z)) 0 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
  have v₁ : Tendsto (fun z => best δ/(1+g z)) (𝓝[>] (0:ℝ)) (𝓝 (best δ)) := by
    simpa only [Function.comp_def,add_zero,div_one] using k.tendsto.comp v
  have v₂ : Tendsto (fun z => factor δ (g z)) (𝓝[>] (0:ℝ)) (𝓝 (best δ)) := by
    simpa only [Function.comp_def,factor_zero] using (factor_cont δ).tendsto.comp v
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' v₁ v₂
    (e.mono fun _ z => z.1) (e.mono fun _ z => z.2)

end Modulus

end Kasumi.TransportScale

end

#print axioms Kasumi.TransportScale.amplitude_nonneg
#print axioms Kasumi.TransportScale.amplitude_small
#print axioms Kasumi.TransportScale.amplitude_cont
#print axioms Kasumi.TransportScale.mobility_pos
#print axioms Kasumi.TransportScale.mobility_cont
#print axioms Kasumi.TransportScale.elapsed_rate
#print axioms Kasumi.TransportScale.elapsed_c1
#print axioms Kasumi.TransportScale.elapsed_zero
#print axioms Kasumi.TransportScale.elapsed_mono
#print axioms Kasumi.TransportScale.elapsed_nonneg
#print axioms Kasumi.TransportScale.elapsed_bound
#print axioms Kasumi.TransportScale.best_ge
#print axioms Kasumi.TransportScale.ratio
#print axioms Kasumi.TransportScale.rational
#print axioms Kasumi.TransportScale.mobility_split
#print axioms Kasumi.TransportScale.primitive_rate
#print axioms Kasumi.TransportScale.closed_form
#print axioms Kasumi.TransportScale.rescale
#print axioms Kasumi.TransportScale.scaled_zero
#print axioms Kasumi.TransportScale.scaled_regular
#print axioms Kasumi.TransportScale.asymptotic
#print axioms Kasumi.TransportScale.start_change
#print axioms Kasumi.TransportScale.lift_change
#print axioms Kasumi.TransportScale.span_phase
#print axioms Kasumi.TransportScale.shape_lag
#print axioms Kasumi.TransportScale.slope_floor
#print axioms Kasumi.TransportScale.rate_cap
#print axioms Kasumi.TransportScale.sandwich
#print axioms Kasumi.TransportScale.Path.error_nonneg
#print axioms Kasumi.TransportScale.Path.rough
#print axioms Kasumi.TransportScale.Path.small_phase
#print axioms Kasumi.TransportScale.Path.weighted
#print axioms Kasumi.TransportScale.variable_bound
#print axioms Kasumi.TransportScale.Path.finite_bound
#print axioms Kasumi.TransportScale.factor_cont
#print axioms Kasumi.TransportScale.factor_zero
#print axioms Kasumi.TransportScale.factor_bound
#print axioms Kasumi.TransportScale.level_range
#print axioms Kasumi.TransportScale.amp_level
#print axioms Kasumi.TransportScale.line_path
#print axioms Kasumi.TransportScale.line_bound
#print axioms Kasumi.TransportScale.tube_upper
#print axioms Kasumi.TransportScale.slab_upper
#print axioms Kasumi.TransportScale.displaced_c1
#print axioms Kasumi.TransportScale.probe_c1
#print axioms Kasumi.TransportScale.probe_zero
#print axioms Kasumi.TransportScale.displaced_rate
#print axioms Kasumi.TransportScale.displaced_range
#print axioms Kasumi.TransportScale.displaced_small
#print axioms Kasumi.TransportScale.probe_defect
#print axioms Kasumi.TransportScale.probe_error
#print axioms Kasumi.TransportScale.probe_peak
#print axioms Kasumi.TransportScale.calibration
#print axioms Kasumi.TransportScale.tube_lower
#print axioms Kasumi.TransportScale.sandwich_price
#print axioms Kasumi.TransportScale.optimal
