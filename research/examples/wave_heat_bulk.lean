import wave_heat_profile

/-! WP53. Explicit bulk gains for all eleven constituents.

The complete axial graph reduces to one quadratic in the gas speed
relative to the front, plus a Mach-independent opposite-shear term.
In the thermal time component the signed arctangent profiles yield one
continuous extension, leaving the gas pressure as the only jump. -/
noncomputable section
namespace Kasumi.Drive.Heating
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

section

/-- All eleven axial velocities, before the sum of pair losses is taken. -/
def speeds (M b a x v r : ℝ) : Axial.Species → ℝ
  | .inl (.inl _) => M-x+v
  | .inl (.inr _) => M-x
  | .inr i => M+Hidden.slope b a i*r

def offset (q : Shock.Strength) (Y Z : ℝ) (c : Bool) (p : X) :=
  Shock.velocityScale q c * (Shock.profile q Y Z).a p

theorem seed_speeds (q : Shock.Strength) (M Y Z b a : ℝ) (c : Bool) (p : X) :
    Axial.speed (Onset.seed q M Y Z b a) c p =
      speeds M b a q.Q (offset q Y Z c p) (p 2) := by
  funext i
  rcases i with ((_|_)|_) <;> rfl

theorem complete_graph {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    Axial.power w 1 = Fintype.card ι * (∑ i, (w i)^2) - (∑ i, w i)^2 := by
  have h (i : ι) : Axial.force w 1 i = (∑ j, w j) - Fintype.card ι * w i := by
    simp [Axial.force,Finset.sum_sub_distrib]
  have e (i : ι) : w i * (Fintype.card ι * w i) = Fintype.card ι * (w i)^2 := by ring
  simp only [Axial.power,h,mul_sub,e,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

theorem sum_speeds (M b a x v r : ℝ) :
    (∑ i, speeds M b a x v r i) = 11*M - 3*x + v := by
  simp +decide [Axial.Species,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_four,
    Fintype.sum_bool,speeds,Hidden.slope]
  ring

theorem sum_squares (M b a x v r : ℝ) :
    (∑ i, (speeds M b a x v r i)^2) =
      (M-x+v)^2 + 2*(M-x)^2 + 8*M^2 + 4*(b^2+a^2)*r^2 := by
  simp +decide [Axial.Species,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_four,
    Fintype.sum_bool,speeds,Hidden.slope]
  ring

/-- Two gas/slider pairs, eight gas/shear pairs and sixteen slider/shear
pairs.  All terms induced by opposite shears are collected separately. -/
def network (x v : ℝ) := 2*v^2 + 8*(v-x)^2 + 16*x^2

theorem power (M b a x v r : ℝ) :
    Axial.power (speeds M b a x v r) 1 = network x v + 44*(b^2+a^2)*r^2 := by
  have hc : Fintype.card Axial.Species = 11 := by decide
  rw [complete_graph,hc,sum_speeds,sum_squares,network]
  push_cast
  ring

def independent (b a : ℝ) (p : X) := 4*(Slide.drift p)^2 + 44*(b^2+a^2)*(p 2)^2

theorem drag_density (M Y Z b a x : ℝ) (c : Bool) (p : X) :
    (field M Y Z b a x).drag c p =
      independent b a p + network (wave x).Q (offset (wave x) Y Z c p) := by
  let q := wave x
  change (Axial.link (M-q.Q) Onset.weight Axial.receiver
    (Onset.seed q M Y Z b a)).drag c p = _
  rw [Axial.drag]
  change ((Active.base q M Y Z).overlay b a M).drag c p +
    Axial.power (Axial.speed (Onset.seed q M Y Z b a) c p) 1 = _
  rw [overlay_drag,(Active.channels q M Y Z).2.2.1,Slide.drag,seed_speeds,power,independent]
  dsimp only [q]
  ring

end

section

variable (Y Z : ℝ) {x y l u A T : ℝ} {W : Set X} {p : X}

theorem scale_eq (hx : 1 < x) :
    Shock.velocityScale (wave x) true = (x + 2*(1/x))/3 := by
  have hn : 0 < x := one_pos.trans hx
  simp only [Shock.velocityScale,if_true,Shock.Strength.R,wave_Q hx]
  field_simp
  ring

theorem scale_bounds (c : Bool) (hx : 1 < x) :
    0 ≤ Shock.velocityScale (wave x) c ∧ Shock.velocityScale (wave x) c ≤ x := by
  cases c
  · exact ⟨(wave x).Q_pos.le,(wave_Q hx).le⟩
  exact ⟨(div_pos (wave x).Q_pos (wave x).R_pos).le,
    (div_le_self (wave x).Q_pos.le (wave x).compressive.le).trans_eq (wave_Q hx)⟩

theorem scale_slope (c : Bool) (hx : 1 < x) (hy : 1 < y) :
    |Shock.velocityScale (wave x) c - Shock.velocityScale (wave y) c| ≤ |x-y| := by
  cases c
  · simp [Shock.velocityScale,wave_Q hx,wave_Q hy]
  rw [scale_eq hx,scale_eq hy,← sub_div,
    show x + 2*(1/x) - (y + 2*(1/y)) = x-y + 2*(1/x-1/y) by ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [inverse_slope hx.le hy.le]

theorem scale_contrast (c d : Bool) (hx : 1 < x) (hu : x ≤ u) :
    |Shock.velocityScale (wave x) c - Shock.velocityScale (wave x) d| ≤
      4/3*(u-1) := by
  have aux (i : Bool) : x - 4/3*(u-1) ≤ Shock.velocityScale (wave x) i := by
    cases i
    · change _ ≤ (wave x).Q
      rw [wave_Q hx]
      linarith
    rw [scale_eq hx]
    have h : 2-x ≤ 1/x := by
      rw [le_div_iff₀ (one_pos.trans hx)]
      nlinarith [sq_nonneg (x-1)]
    linarith
  obtain ⟨_,hc⟩ := scale_bounds c hx
  obtain ⟨_,hd⟩ := scale_bounds d hx
  exact abs_sub_le_iff.mpr ⟨by linarith [aux d],by linarith [aux c]⟩

theorem offset_bounds (h : Support Y Z W A T) (hp : p ∈ W) (c : Bool)
    (hx : 1 < x) (hu : x ≤ u) :
    0 ≤ offset (wave x) Y Z c p ∧ offset (wave x) Y Z c p ≤ u * Real.exp A := by
  have e := amplitude_bound (h.transverse p hp) hx.le
  rw [← amplitude_eq Y Z hx] at e
  obtain ⟨hs,ht⟩ := scale_bounds c hx
  have hv := ((Shock.profile (wave x) Y Z).pos p).le
  exact ⟨mul_nonneg hs hv,mul_le_mul (ht.trans hu)
    ((le_abs_self _).trans e) hv (hs.trans (ht.trans hu))⟩

theorem offset_slope (h : Support Y Z W A T) (hp : p ∈ W) (c : Bool)
    (hx : 1 < x) (hy : 1 < y) (hu : y ≤ u) :
    |offset (wave x) Y Z c p - offset (wave y) Y Z c p| ≤
      (Real.exp A + u * (Real.exp A * A)) * |x-y| := by
  have hs := h.transverse p hp
  have hv := scale_bounds c hy
  rw [offset,offset,amplitude_eq Y Z hx,amplitude_eq Y Z hy]
  refine (product_bound (scale_slope c hx hy) (amplitude_slope hs hx.le hy.le)
    (amplitude_bound hs hx.le) ((abs_of_nonneg hv.1).trans_le (hv.2.trans hu))).trans_eq ?_
  ring

theorem offset_jump (h : Support Y Z W A T) (hp : p ∈ W) (c d : Bool)
    (hx : 1 < x) (hu : x ≤ u) :
    |offset (wave x) Y Z c p - offset (wave x) Y Z d p| ≤
      4/3*(u-1) * Real.exp A := by
  rw [offset,offset,← sub_mul,abs_mul,amplitude_eq Y Z hx]
  exact mul_le_mul (scale_contrast c d hx hu) (amplitude_bound (h.transverse p hp) hx.le)
    (abs_nonneg _) ((abs_nonneg _).trans (scale_contrast c d hx hu))

end

section

theorem square_change {v w R : ℝ} (hv : |v| ≤ R) (hw : |w| ≤ R) :
    |v^2-w^2| ≤ 2*R * |v-w| := by
  rw [sq_sub_sq,abs_mul]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  linarith

theorem network_change {x y v w R : ℝ} (hx : x ∈ Icc 0 R) (hy : y ∈ Icc 0 R)
    (hv : v ∈ Icc 0 R) (hw : w ∈ Icc 0 R) :
    |network x v-network y w| ≤ 20*R * |v-w| + 48*R * |x-y| := by
  have hR := hx.1.trans hx.2
  have h₁ := square_change ((abs_of_nonneg hv.1).trans_le hv.2)
    ((abs_of_nonneg hw.1).trans_le hw.2)
  have h₂ := square_change ((abs_of_nonneg hx.1).trans_le hx.2)
    ((abs_of_nonneg hy.1).trans_le hy.2)
  have h₃ := square_change
    (show |v-x| ≤ R from abs_sub_le_iff.mpr
      ⟨(sub_le_self _ hx.1).trans hv.2,(sub_le_self _ hv.1).trans hx.2⟩)
    (show |w-y| ≤ R from abs_sub_le_iff.mpr
      ⟨(sub_le_self _ hy.1).trans hw.2,(sub_le_self _ hw.1).trans hy.2⟩)
  rw [sub_sub_sub_comm v x w y] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity))
  rw [show network x v - network y w = 2*(v^2-w^2) +
    8*((v-x)^2-(w-y)^2) + 16*(x^2-y^2) by unfold network; ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  norm_num
  linarith only [h₁,h₂,h₄]

def dragSlope (u A : ℝ) :=
  20*(u * Real.exp A)*(Real.exp A + u*(Real.exp A * A)) + 48*(u * Real.exp A)

def dragJump (u A : ℝ) := 20*(u * Real.exp A)*(4/3*(u-1) * Real.exp A)

def dragRate (W : Set X) (B u A : ℝ) := bulkRate W (dragSlope u A) (dragJump u A) B

variable (M Y Z b a : ℝ) {l u A T B D : ℝ} {W : Set X} {φ : Scalar}

theorem drag_control (hl : 1 < l) (hu : 1 ≤ u) (h : Support Y Z W A T) :
    PairControl (Icc l u) W (fun x => (field M Y Z b a x).drag)
      (dragSlope u A) (dragJump u A) := by
  have hA := h.phase_nonneg
  have hu' := zero_le_one.trans hu
  have hh : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr hA
  have interval (x : ℝ) (hx : x ∈ Icc l u) : x ∈ Icc 0 (u * Real.exp A) :=
    ⟨zero_le_one.trans (hl.le.trans hx.1),hx.2.trans (le_mul_of_one_le_right hu' hh)⟩
  refine ⟨by unfold dragSlope; positivity,by unfold dragJump; have := sub_nonneg.mpr hu; positivity,
    ?_,?_⟩
  · intro c p hp x hx y hy
    have h₁ := hl.trans_le hx.1
    have h₂ := hl.trans_le hy.1
    simp only [Real.dist_eq,drag_density,wave_Q h₁,wave_Q h₂,add_sub_add_left_eq_sub]
    refine (network_change (interval x hx) (interval y hy)
      (offset_bounds Y Z h hp c h₁ hx.2) (offset_bounds Y Z h hp c h₂ hy.2)).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left
      (offset_slope Y Z h hp c h₁ h₂ hy.2) (by positivity)) le_rfl).trans_eq ?_
    unfold dragSlope
    ring
  intro c d p hp y hy
  have h₂ := hl.trans_le hy.1
  simp only [Real.dist_eq,drag_density,wave_Q h₂,add_sub_add_left_eq_sub]
  refine (network_change (interval y hy) (interval y hy)
    (offset_bounds Y Z h hp c h₂ hy.2) (offset_bounds Y Z h hp d h₂ hy.2)).trans ?_
  rw [sub_self,abs_zero,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_left (offset_jump Y Z h hp c d h₂ hy.2) (by positivity)

theorem drag_rate (hl : 1 < l) (hu : 1 ≤ u) (t : Envelope φ B D)
    (h : Support Y Z (tsupport φ) A T) :
    Varies (Icc l u) (fun x =>
      (field M Y Z b a x).geo.body φ (field M Y Z b a x).drag)
        (dragRate (tsupport φ) B u A) :=
  weighted_body M (f := fun x => (field M Y Z b a x).drag) hl t.test.compact
    t.test.smooth.continuous (subset_tsupport φ) (value_nonneg t) (fun p _ => t.values p)
      (drag_control M Y Z b a hl hu h)
      (fun _ hx => density_continuous (f := fun x => (field M Y Z b a x).drag)
        (drag_smooth M Y Z b a) (hl.trans_le hx.1))

end

section

variable (M Y Z b a : ℝ) {x y : ℝ}

def gasHeat (x : ℝ) (c : Bool) := if c then pressure x else 1/2

theorem gas_energy (q : Shock.Strength) (c : Bool) (p : X) :
    ((Onset.background q M Y Z b a).field c Axial.gas).thermal 0 p = gasHeat q.Q c := by
  let f := Shock.profile q Y Z
  have he := (f.pos p).ne'
  change Shock.densityScale q c / (f.a p)^2 * 1 *
    (Shock.energyScale q c * (f.a p)^2 + 0) + 0 = _
  rw [mul_one,add_zero,add_zero,show Shock.densityScale q c / (f.a p)^2 *
    (Shock.energyScale q c * (f.a p)^2) = Shock.densityScale q c * Shock.energyScale q c by
      field_simp; ring]
  cases c
  · change 1*q.up = 1/2
    rw [one_mul,q.up_eq]
  exact pressure_of_strength q

theorem slider_energy (q : Shock.Strength) (c i : Bool) (p : X) :
    ((Onset.background q M Y Z b a).field c (.inl (.inr i))).thermal 0 p =
      2 + p 0 - Slide.drift p ^ 2 / 2 -
        Slide.offset c * Real.arctan (Slide.distance (M-q.Q) p) := by
  change 1*1*(2 + p 0 - Slide.drift p ^ 2 / 2 -
    Slide.offset c * Slide.distance (M-q.Q) p +
    PositiveSlide.offsetEnergy (M-q.Q) c p) + 0 = _
  unfold PositiveSlide.offsetEnergy
  ring

theorem shear_energy (q : Shock.Strength) (c : Bool) (i : Hidden.I) (p : X) :
    ((Onset.background q M Y Z b a).field c (.inr i)).thermal 0 p =
      1 + (Hidden.slope b a i)^2 * p 0 := by
  change 1*1*(1+(Hidden.slope b a i)^2 * p 0+0) + 0 = _
  ring

theorem shear_sum (p : X) :
    (∑ i : Hidden.I, (1 + (Hidden.slope b a i)^2 * p 0)) = 8 + 4*(b^2+a^2)*p 0 := by
  simp +decide [Fintype.sum_prod_type,Fin.sum_univ_four,Fintype.sum_bool,Hidden.slope]
  ring

def baseline (b a : ℝ) (p : X) := 13 + 2*p 0 - Slide.drift p ^ 2 + 4*(b^2+a^2)*p 0

theorem energy_density (x : ℝ) (c : Bool) (p : X) :
    (field M Y Z b a x).sumCurrent Bulk.Field.thermal c 0 p =
      baseline b a p + gasHeat (wave x).Q c -
        Slide.sign c * Real.arctan (Slide.distance (M-(wave x).Q) p) := by
  let q := wave x
  let v := Trigger.path b M q.Q (1/8)
  let w := Ignition.source b M q.Q (1/8) v
  have e := Carrier.thermal_sum (Onset.pair q M Y Z b a) v w
  change (Carrier.shift (Onset.background q M Y Z b a) Onset.liquid Onset.solid v w).sumCurrent
    Bulk.Field.thermal c 0 p = baseline b a p + gasHeat q.Q c -
      Slide.sign c * Real.arctan (Slide.distance (M-q.Q) p)
  rw [e]
  change (∑ i : Axial.Species, ((Onset.background q M Y Z b a).field c i).thermal 0 p)+1 = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_bool]
  have h := gas_energy M Y Z b a q c p
  unfold Axial.gas at h
  rw [h,slider_energy,slider_energy]
  simp only [shear_energy,shear_sum,Slide.offset,baseline]
  ring

/-- The two sliding constituents yield a continuous energy profile
across the front. Only the gas pressure remains discontinuous. -/
def energy (M b a x : ℝ) (c : Bool) (p : X) :=
  baseline b a p + gasHeat x c - Real.arctan |Slide.distance (M-x) p|

theorem energy_on_cell (hx : 1 < x) (c : Bool) {p : X} (hp : p ∈ (shape M x).cell c) :
    (field M Y Z b a x).sumCurrent Bulk.Field.thermal c 0 p = energy M b a x c p := by
  rw [energy_density,wave_Q hx,energy]
  cases c
  · change 0 < (-1:ℝ)*Slide.distance (M-(wave x).Q) p at hp
    rw [wave_Q hx] at hp
    rw [abs_of_neg (show Slide.distance (M-x) p < 0 by linarith),Real.arctan_neg]
    simp [Slide.sign]
  change 0 < (1:ℝ)*Slide.distance (M-(wave x).Q) p at hp
  rw [wave_Q hx] at hp
  rw [abs_of_pos (show 0 < Slide.distance (M-x) p by linarith)]
  simp [Slide.sign]

theorem growth_eq (hx : 1 < x) (φ : Scalar) :
    (field M Y Z b a x).growth φ = -(shape M x).body (dx 0 φ) (energy M b a x) := by
  refine congrArg Neg.neg (Finset.sum_congr rfl fun c _ =>
    setIntegral_congr_fun (cell_measurable M x c) ?_)
  intro p hp
  exact congrArg (fun r => r * dx 0 φ p) (energy_on_cell M Y Z b a hx c hp)

end

section

theorem arctan_slope (x y : ℝ) : |Real.arctan x - Real.arctan y| ≤ |x-y| := by
  have h (v : ℝ) : ‖deriv Real.arctan v‖ ≤ 1 := by
    rw [(Real.hasDerivAt_arctan v).deriv,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg _))
  have g := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun v _ => (Real.hasDerivAt_arctan v).differentiableAt)
    (fun v _ => h v) convex_univ (mem_univ y) (mem_univ x)
  simpa only [one_mul,Real.norm_eq_abs] using g

variable (M Y Z b a : ℝ) {l u x y A T B D : ℝ} {W : Set X} {φ : Scalar}

theorem gas_bound (c : Bool) (hx : 1 ≤ x) (hu : x ≤ u) :
    gasHeat x c ∈ Icc (1/2) (pressure u) := by
  have f {z : ℝ} (hz : 1 ≤ z) : 1/2 ≤ pressure z := by unfold pressure; nlinarith
  cases c
  · exact ⟨le_rfl,f (hx.trans hu)⟩
  change pressure x ∈ _
  refine ⟨f hx,?_⟩
  unfold pressure
  nlinarith

theorem gas_slope (c : Bool) (hx : 1 ≤ x) (hy : 1 ≤ y) (hu : x ≤ u) (hv : y ≤ u) :
    |gasHeat x c - gasHeat y c| ≤ 4*u/3 * |x-y| := by
  have h := zero_le_one.trans (hx.trans hu)
  cases c
  · simp only [gasHeat, Bool.false_eq_true,if_false,sub_self,abs_zero]
    positivity
  change |pressure x - pressure y| ≤ _
  rw [show pressure x - pressure y = 2*(x+y)/3*(x-y) by unfold pressure; ring,
    abs_mul,abs_of_nonneg (show 0 ≤ 2*(x+y)/3 by linarith)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem advected_slope (p : X) (hp : |p 0| ≤ T) (x y : ℝ) :
    |Real.arctan |Slide.distance (M-x) p| - Real.arctan (|Slide.distance (M-y) p|)| ≤
      T * |x-y| := by
  refine (arctan_slope _ _).trans ((abs_abs_sub_abs_le _ _).trans ?_)
  rw [Slide.distance,Slide.distance,sub_sub_sub_cancel_left,← sub_mul,
    sub_sub_sub_cancel_left,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

theorem energy_control (hl : 1 < l) (hu : 1 ≤ u) (h : Support Y Z W A T) :
    PairControl (Icc l u) W (energy M b a) (4*u/3+T) (pressure u-1/2) := by
  have hT := h.time_nonneg
  refine ⟨by linarith,by unfold pressure; nlinarith,?_,?_⟩
  · intro c p hp x hx y hy
    rw [Real.dist_eq,energy,energy,sub_sub_sub_comm,add_sub_add_left_eq_sub,add_mul]
    exact (abs_sub _ _).trans (add_le_add
      (gas_slope c (hl.le.trans hx.1) (hl.le.trans hy.1) hx.2 hy.2)
      (advected_slope M p (h.time p hp) x y))
  intro c d p _ y hy
  rw [Real.dist_eq,energy,energy,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub]
  obtain ⟨hc,hc'⟩ := gas_bound c (hl.le.trans hy.1) hy.2
  obtain ⟨hd,hd'⟩ := gas_bound d (hl.le.trans hy.1) hy.2
  exact abs_sub_le_iff.mpr ⟨sub_le_sub hc' hd,sub_le_sub hd' hc⟩

theorem derivative_support (i : Slot) (φ : Scalar) : Function.support (dx i φ) ⊆ tsupport φ := by
  intro p hp
  apply tsupport_fderiv_subset ℝ
  apply subset_tsupport
  intro h
  exact hp (by simp [dx,show fderiv ℝ φ p = 0 from h])

theorem energy_continuous (x : ℝ) (c : Bool) : Continuous (energy M b a x c) := by
  unfold energy baseline Slide.drift Slide.distance
  refine Continuous.sub (by fun_prop) ?_
  exact Real.continuous_arctan.comp (show Continuous (fun p : X => |p 1 - (M-x)*p 0|) by
    fun_prop)

def growthRate (W : Set X) (D u T : ℝ) :=
  bulkRate W (4*u/3+T) (pressure u-1/2) D

theorem growth_rate (hl : 1 < l) (hu : 1 ≤ u) (t : Envelope φ B D)
    (h : Support Y Z (tsupport φ) A T) :
    Varies (Icc l u) (fun x => (field M Y Z b a x).growth φ)
      (growthRate (tsupport φ) D u T) := by
  have v := weighted_body M hl t.test.compact (dx_cont t.test.smooth 0)
    (derivative_support _ _) (derivative_nonneg t) (fun p _ => derivative t 0 p)
    (energy_control M Y Z b a hl hu h) (fun x _ => energy_continuous M b a x)
  refine ⟨v.1,fun x hx y hy => ?_⟩
  change |(field M Y Z b a x).growth φ - (field M Y Z b a y).growth φ| ≤ _
  rw [growth_eq M Y Z b a (hl.trans_le hx.1),growth_eq M Y Z b a (hl.trans_le hy.1),
    neg_sub_neg,abs_sub_comm]
  exact v.2 x hx y hy

end

end Kasumi.Drive.Heating
end

#print axioms Kasumi.Drive.Heating.seed_speeds
#print axioms Kasumi.Drive.Heating.complete_graph
#print axioms Kasumi.Drive.Heating.sum_speeds
#print axioms Kasumi.Drive.Heating.sum_squares
#print axioms Kasumi.Drive.Heating.power
#print axioms Kasumi.Drive.Heating.drag_density
#print axioms Kasumi.Drive.Heating.scale_eq
#print axioms Kasumi.Drive.Heating.scale_bounds
#print axioms Kasumi.Drive.Heating.scale_slope
#print axioms Kasumi.Drive.Heating.scale_contrast
#print axioms Kasumi.Drive.Heating.offset_bounds
#print axioms Kasumi.Drive.Heating.offset_slope
#print axioms Kasumi.Drive.Heating.offset_jump
#print axioms Kasumi.Drive.Heating.square_change
#print axioms Kasumi.Drive.Heating.network_change
#print axioms Kasumi.Drive.Heating.drag_control
#print axioms Kasumi.Drive.Heating.drag_rate
#print axioms Kasumi.Drive.Heating.gas_energy
#print axioms Kasumi.Drive.Heating.slider_energy
#print axioms Kasumi.Drive.Heating.shear_energy
#print axioms Kasumi.Drive.Heating.shear_sum
#print axioms Kasumi.Drive.Heating.energy_density
#print axioms Kasumi.Drive.Heating.energy_on_cell
#print axioms Kasumi.Drive.Heating.growth_eq
#print axioms Kasumi.Drive.Heating.arctan_slope
#print axioms Kasumi.Drive.Heating.gas_bound
#print axioms Kasumi.Drive.Heating.gas_slope
#print axioms Kasumi.Drive.Heating.advected_slope
#print axioms Kasumi.Drive.Heating.energy_control
#print axioms Kasumi.Drive.Heating.derivative_support
#print axioms Kasumi.Drive.Heating.energy_continuous
#print axioms Kasumi.Drive.Heating.growth_rate
