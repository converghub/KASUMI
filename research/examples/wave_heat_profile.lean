import wave_heat_window

/-! WP53. Exact viscous losses and moving-sheet estimates.

The selected energy transfer and the axial network leave the two sheet
channels unchanged. Compression work and shock heating have different
Mach laws and share the same transverse exponential profile. -/
noncomputable section
namespace Kasumi.Drive.Heating
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

section

variable (M Y Z : ℝ) {b a l u x : ℝ} {φ : Scalar}

theorem window (hx : 1 < x) (t : Test univ φ) : (shape M x).window φ = ∫ p, φ p := by
  have hw : IsCompact (tsupport φ) := t.compact
  have ha : Represents (tsupport φ) (shape M x).cell ((chart M hw).pattern x) :=
    classified M 0 0 hw hx 0 0
  have hs (p : X) (hp : p ∉ tsupport φ) : φ p = 0 := by
    by_contra h
    exact hp (subset_tsupport φ h)
  have e := (assemble_integral M hw x (fun _ => φ) (fun _ => t.smooth.continuous)
    (fun _ => hs)).2
  rw [Geometry.window,← e,← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  refine integral_congr_ae ?_
  filter_upwards [ha.cover] with p hp
  obtain ⟨c,hc⟩ := hp.exists
  exact assemble_eq (U := fun _ => φ) hp hc

def viscDensity (b a : ℝ) (d : Bool) := if d then 2*b^2 + 4*a^2 else 2 + 2*b^2

theorem layers (q : Shock.Strength) (hb : 0 ≤ b) (ha : 0 ≤ a) :
    Axial.Layers (Onset.seed q M Y Z b a) (M-q.Q) := by
  obtain ⟨ψ,_,_,_,_,hw,_⟩ := Active.sample q M Y Z 1 one_pos
  rw [(Onset.realize q M Y Z hb ha ψ hw).1]
  exact Axial.layers_initial _ _ _ _ _ _ _

theorem visc_density (hb : 0 ≤ b) (ha : 0 ≤ a) (x : ℝ) (d : Bool) (c : Bool) (p : X) :
    (field M Y Z b a x).visc d c p = viscDensity b a d := by
  let q := wave x
  change (Axial.link (M-q.Q) Onset.weight Axial.receiver
    (Onset.seed q M Y Z b a)).visc d c p = _
  rw [Axial.visc Axial.receiver (layers M Y Z q hb ha),Onset.seed,overlay_visc,
    (Active.channels q M Y Z).2.2.2,Slide.visc]
  cases d <;> simp [viscDensity,Hidden.mix_solid,Hidden.mix_fluid]

theorem visc_eq (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x) (t : Test univ φ) (d : Bool) :
    (field M Y Z b a x).geo.body φ ((field M Y Z b a x).visc d) =
      viscDensity b a d * ∫ p, φ p := by
  change (shape M x).body _ _ = _
  rw [← window M hx t]
  simp only [Geometry.body,visc_density M Y Z hb ha,Geometry.window,
    integral_const_mul,Finset.mul_sum]

theorem visc (hb : 0 ≤ b) (ha : 0 ≤ a) (hl : 1 < l) (t : Test univ φ) (d : Bool) :
    Varies (Icc l u) (fun x => (field M Y Z b a x).geo.body φ
      ((field M Y Z b a x).visc d)) 0 :=
  varies_congr (varies_constant _ (viscDensity b a d * ∫ p, φ p))
    fun _ hx => (visc_eq M Y Z hb ha (hl.trans_le hx.1) t d).symm

theorem sheet_identities (hb : 0 ≤ b) (ha : 0 ≤ a) (x : ℝ) :
    (field M Y Z b a x).press = (Shock.sample (wave x) M Y Z).press ∧
    (field M Y Z b a x).shock = (Shock.sample (wave x) M Y Z).shock ∧
    (field M Y Z b a x).slip = (Slide.flow (M-(wave x).Q)).slip := by
  let q := wave x
  let v := Trigger.path b M q.Q (1/8)
  let w := Ignition.source b M q.Q (1/8) v
  obtain ⟨h₀,h₁,h₂⟩ := Carrier.sheets (Onset.pair q M Y Z b a) v w
  obtain ⟨ψ,_,_,_,_,hw,_⟩ := Active.sample q M Y Z 1 one_pos
  let r := (Active.base q M Y Z).geo.window ψ
  let d := 2*r*b^2
  let D := d+2*r*a^2
  obtain ⟨e₁,e₂⟩ := Onset.realize q M Y Z hb ha ψ hw
  obtain ⟨s₀,s₁,s₂⟩ := PositiveSlide.surfaces q M Y Z ψ D d Onset.weight
  obtain ⟨k₀,k₁,k₂⟩ := Axial.surface Axial.receiver (Axial.layers_initial q M Y Z ψ D d)
    Onset.weight
  obtain ⟨c₀,c₁,c₂⟩ := overlay_sheets (Active.base q M Y Z) b a M
  obtain ⟨u₁,u₂,_⟩ := Active.channels q M Y Z
  have u₀ : (Active.base q M Y Z).press = (Shock.sample q M Y Z).press := by
    funext y
    rw [Active.base,(joined_surface (Shock.sample q M Y Z) (Slide.flow (M-q.Q)) rfl y).1,
      Slide.press,add_zero]
  exact ⟨h₀.trans ((congrArg (fun z => z.press) e₂).trans
      (s₀.trans (k₀.trans ((congrArg (fun z => z.press) e₁.symm).trans (c₀.trans u₀))))),
    h₁.trans ((congrArg (fun z => z.shock) e₂).trans
      (s₁.trans (k₁.trans ((congrArg (fun z => z.shock) e₁.symm).trans (c₁.trans u₁))))),
    h₂.trans ((congrArg (fun z => z.slip) e₂).trans
      (s₂.trans (k₂.trans ((congrArg (fun z => z.slip) e₁.symm).trans (c₂.trans u₂)))))⟩

theorem surfaces (hb : 0 ≤ b) (ha : 0 ≤ a) (x : ℝ) :
    (field M Y Z b a x).shock = (Shock.sample (wave x) M Y Z).shock ∧
    (field M Y Z b a x).slip = (Slide.flow (M-(wave x).Q)).slip :=
  (sheet_identities M Y Z hb ha x).2

theorem slip_density (hb : 0 ≤ b) (ha : 0 ≤ a) (x : ℝ) (y : Vec) :
    (field M Y Z b a x).slip y = 2 := by
  rw [(surfaces M Y Z hb ha x).2,Slide.slip]

theorem shock_density (hb : 0 ≤ b) (ha : 0 ≤ a) (x : ℝ) (y : Vec) :
    (field M Y Z b a x).shock y =
      (wave x).loss * (Shock.profile (wave x) Y Z).a (point M x y) := by
  rw [(surfaces M Y Z hb ha x).1,Shock.sample,Shock.shock]
  rfl

end

section

/-- The transverse phase before division by relative Mach number. -/
def phase (Y Z : ℝ) (p : X) := -Z * p 2 + Y * p 3

/-- The test may have either sign and can straddle time zero. -/
structure Support (Y Z : ℝ) (W : Set X) (A T : ℝ) : Prop where
  phase_nonneg : 0 ≤ A
  time_nonneg : 0 ≤ T
  transverse : ∀ p ∈ W, |phase Y Z p| ≤ A
  time : ∀ p ∈ W, |p 0| ≤ T

variable (M Y Z : ℝ) {l u x y s t A T : ℝ} {W : Set X}

theorem support (hw : IsCompact W) : ∃ A T, Support Y Z W A T := by
  have h : Continuous (phase Y Z) := by unfold phase; fun_prop
  obtain ⟨a,ha⟩ := hw.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨b,hb⟩ := hw.exists_bound_of_continuousOn (continuous_apply (0 : Slot)).continuousOn
  exact ⟨_,_,le_max_right a 0,le_max_right b 0,
    fun p hp => (Real.norm_eq_abs _).symm.trans_le ((ha p hp).trans (le_max_left _ _)),
    fun p hp => (Real.norm_eq_abs _).symm.trans_le ((hb p hp).trans (le_max_left _ _))⟩

theorem projected_phase (h : Support Y Z W A T) (y : Vec) (hy : y ∈ footprint W) :
    |-Z*y 1 + Y*y 2| ≤ A := by
  obtain ⟨p,hp,rfl⟩ := hy
  exact h.transverse p hp

theorem exp_bound (hs : s ≤ A) (ht : t ≤ A) :
    |Real.exp s - Real.exp t| ≤ Real.exp A * |s-t| := by
  have aux (v w : ℝ) (h : v ≤ A) : Real.exp v - Real.exp w ≤ Real.exp A * |v-w| := by
    have H := Real.add_one_le_exp (w-v)
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at H
    have G := mul_le_mul_of_nonneg_left (le_abs_self (v-w)) (Real.exp_pos v).le
    exact le_trans (by nlinarith only [H,G])
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (abs_nonneg (v-w)))
  refine abs_sub_le_iff.mpr ⟨aux s t hs,?_⟩
  rw [abs_sub_comm]
  exact aux t s ht

theorem inverse_slope (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |1/x-1/y| ≤ |x-y| := by
  have hx' := zero_lt_one.trans_le hx
  have hy' := zero_lt_one.trans_le hy
  rw [div_sub_div _ _ hx'.ne' hy'.ne',one_mul,mul_one,abs_div,
    abs_of_pos (mul_pos hx' hy'),abs_sub_comm y x]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy)

def amplitude (s x : ℝ) := Real.exp (s/x)

theorem amplitude_bound (hs : |s| ≤ A) (hx : 1 ≤ x) :
    |amplitude s x| ≤ Real.exp A := by
  rw [amplitude,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le hx)]
  exact (div_le_self (abs_nonneg _) hx).trans hs

theorem amplitude_slope (hs : |s| ≤ A) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |amplitude s x - amplitude s y| ≤ Real.exp A * A * |x-y| := by
  have aux (z : ℝ) (hz : 1 ≤ z) : s/z ≤ A :=
    Real.exp_le_exp.mp ((le_abs_self _).trans (amplitude_bound hs hz))
  refine (exp_bound (aux x hx) (aux y hy)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [show s/x - s/y = s*(1/x-1/y) by ring,abs_mul]
  exact mul_le_mul hs (inverse_slope hx hy) (abs_nonneg _) ((abs_nonneg _).trans hs)

theorem amplitude_eq (hx : 1 < x) (p : X) :
    (Shock.profile (wave x) Y Z).a p = amplitude (phase Y Z p) x := by
  change Real.exp (-Z / (wave x).Q * p 2 + Y / (wave x).Q * p 3) = _
  rw [wave_Q hx,amplitude,phase]
  congr 1
  ring

theorem heat_bound (hx : 1 ≤ x) (h : x ≤ u) : |heat x| ≤ heat u := by
  rw [abs_of_nonneg (heat_nonneg hx)]
  exact heat_strict.monotoneOn hx (hx.trans h) h

theorem heat_slope (hx : 1 ≤ x) (hy : 1 ≤ y) (h : x ≤ u) (k : y ≤ u) :
    |heat x - heat y| ≤ 2*u^2/3 * |x-y| := by
  rcases le_total x y with hxy|hyx
  · obtain ⟨a,b⟩ := heat_secant hx hxy k
    rwa [abs_sub_comm,abs_of_nonneg a,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr hxy)]
  obtain ⟨a,b⟩ := heat_secant hy hyx h
  rwa [abs_of_nonneg a,abs_of_nonneg (sub_nonneg.mpr hyx)]

end

section

variable (M Y Z : ℝ) {b a x : ℝ}

theorem compression (b a x : ℝ) : (field M Y Z b a x).compression = 0 := by
  let q := wave x
  change ((Active.base q M Y Z).overlay b a M).compression = 0
  funext c p
  rw [overlay_compression,Active.base,(joined_bulk (Shock.sample q M Y Z)
    (Slide.flow (M-q.Q)) c p).1,Slide.compression,Shock.sample,Shock.compression_zero,zero_add]
  rfl

def work (x : ℝ) := x*(x^2-1)/(x^2+2)

theorem work_eq (q : Shock.Strength) : q.work = work q.Q := by
  unfold work Shock.Strength.work Shock.Strength.R
  field_simp
  ring

theorem press_law (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x) (p : Vec) :
    (field M Y Z b a x).press p = work x * amplitude (-Z*p 1+Y*p 2) x := by
  rw [(sheet_identities M Y Z hb ha x).1,Shock.sample,Shock.press,
    work_eq,wave_Q hx,amplitude_eq Y Z hx]
  rfl

theorem reversible_eq (b a x : ℝ) (φ : Scalar) :
    (field M Y Z b a x).reversible φ = (shape M x).sheet φ (field M Y Z b a x).press := by
  rw [Flow.reversible,compression]
  simp [Geometry.body]
  rfl

end

section

variable (M Y Z : ℝ) {l u x y b a A T B D : ℝ} {φ : Scalar}

theorem point_continuous (hx : 1 < x) : Continuous (point M x) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (point_smooth M (z := (x,p)) hx).continuousAt.comp
    (show ContinuousAt (fun p : Vec => (x,p)) p from continuousAt_const.prodMk_nhds continuousAt_id)

theorem shock_law (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x) (p : Vec) :
    (field M Y Z b a x).shock p = heat x * amplitude (-Z*p 1+Y*p 2) x := by
  rw [shock_density M Y Z hb ha,heat_of_strength,wave_Q hx,amplitude_eq Y Z hx]
  rfl

theorem slip_rate (hb : 0 ≤ b) (ha : 0 ≤ a) (hl : 1 < l) (t : Envelope φ B D) :
    Varies (Icc l u) (fun x => (field M Y Z b a x).geo.sheet φ
      (field M Y Z b a x).slip) (2 * D * area (tsupport φ)) := by
  have e : (fun x => (field M Y Z b a x).slip) = fun _ _ => 2 :=
    funext fun x => funext (slip_density M Y Z hb ha x)
  have h := integrated_sheet_rate M (u := u) (g := fun _ _ => 2) t hl
    (le_refl 0) (by norm_num : (0 : ℝ) ≤ 2)
    (fun _ hx => continuous_const.mul
      (t.test.smooth.continuous.comp (point_continuous M (hl.trans_le hx.1))))
    (fun _ _ => ⟨varies_constant _ _,fun _ _ => by norm_num⟩)
  rw [sheetRate,zero_mul,zero_mul,zero_add,← e] at h
  exact h

def shockSlope (u A : ℝ) := 2*u^2/3 * Real.exp A + heat u * (Real.exp A * A)

def shockRate (W : Set X) (B D u A : ℝ) :=
  sheetRate W B D (shockSlope u A) (heat u * Real.exp A)

theorem shock_control (hb : 0 ≤ b) (ha : 0 ≤ a) (hl : 1 < l) (hu : 1 ≤ u)
    (h : Support Y Z (tsupport φ) A T) (p : Vec) (hp : p ∈ footprint (tsupport φ)) :
    Varies (Icc l u) (fun x => (field M Y Z b a x).shock p) (shockSlope u A) ∧
    ∀ x ∈ Icc l u, |(field M Y Z b a x).shock p| ≤ heat u * Real.exp A := by
  have hA := h.phase_nonneg
  have hH := heat_nonneg hu
  have hs := projected_phase Y Z h p hp
  simp only [Varies]
  refine ⟨⟨by unfold shockSlope; positivity,fun x hx y hy => ?_⟩,fun x hx => ?_⟩
  · have h₁ := hl.trans_le hx.1
    have h₂ := hl.trans_le hy.1
    rw [shock_law M Y Z hb ha h₁,shock_law M Y Z hb ha h₂]
    refine (product_bound (heat_slope h₁.le h₂.le hx.2 hy.2)
      (amplitude_slope hs h₁.le h₂.le) (amplitude_bound hs h₁.le)
      (heat_bound h₂.le hy.2)).trans_eq ?_
    unfold shockSlope
    ring
  have h₁ := hl.trans_le hx.1
  rw [shock_law M Y Z hb ha h₁,abs_mul]
  exact mul_le_mul (heat_bound h₁.le hx.2) (amplitude_bound hs h₁.le) (abs_nonneg _) hH

theorem shock_rate (hb : 0 ≤ b) (ha : 0 ≤ a) (hl : 1 < l) (hu : 1 ≤ u)
    (t : Envelope φ B D) (h : Support Y Z (tsupport φ) A T) :
    Varies (Icc l u) (fun x => (field M Y Z b a x).geo.sheet φ
      (field M Y Z b a x).shock) (shockRate (tsupport φ) B D u A) := by
  have hA := h.phase_nonneg
  have hH := heat_nonneg hu
  refine integrated_sheet_rate M (g := fun x => (field M Y Z b a x).shock) t hl
    (by unfold shockSlope; positivity) (by positivity) ?_
    (shock_control M Y Z hb ha hl hu h)
  intro x hx
  have hpt := point_continuous M (hl.trans_le hx.1)
  refine Continuous.mul ?_ (t.test.smooth.continuous.comp hpt)
  change Continuous (field M Y Z b a x).shock
  rw [show (field M Y Z b a x).shock = _ from funext (shock_density M Y Z hb ha x)]
  exact continuous_const.mul ((Shock.profile (wave x) Y Z).smooth.continuous.comp hpt)

end

section

variable {l u x y : ℝ}

/-- The secant multiplier of the reversible gas work. -/
def multiplier (x y : ℝ) := 1 + 3*(x*y-2) / ((x^2+2)*(y^2+2))

theorem work_difference (x y : ℝ) :
    work x - work y = multiplier x y * (x-y) := by
  unfold work multiplier
  field_simp
  ring

theorem multiplier_bounds (hx : 1 ≤ x) (hy : 1 ≤ y) :
    multiplier x y ∈ Icc 0 (19/16) := by
  have hd : 0 < (x^2+2)*(y^2+2) := by positivity
  have hm := one_le_mul_of_one_le_of_one_le hx hy
  have h₁ : -1 ≤ 3*(x*y-2) / ((x^2+2)*(y^2+2)) := by
    rw [le_div_iff₀ hd]
    nlinarith [sq_nonneg (x*y)]
  have h₂ : 3*(x*y-2) / ((x^2+2)*(y^2+2)) ≤ 3/16 := by
    rw [div_le_iff₀ hd]
    nlinarith only [sq_nonneg (x*y-6),sq_nonneg (x-y)]
  exact ⟨by unfold multiplier; linarith,by unfold multiplier; linarith⟩

theorem work_nonneg (hx : 1 ≤ x) : 0 ≤ work x :=
  div_nonneg (mul_nonneg (zero_le_one.trans hx) (by nlinarith)) (by positivity)

theorem work_bound (hx : 1 ≤ x) (hu : x ≤ u) : |work x| ≤ work u := by
  rw [abs_of_nonneg (work_nonneg hx)]
  apply sub_nonneg.mp
  rw [work_difference]
  exact mul_nonneg (multiplier_bounds (hx.trans hu) hx).1 (sub_nonneg.mpr hu)

theorem work_slope (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |work x - work y| ≤ 19/16 * |x-y| := by
  obtain ⟨ha,hb⟩ := multiplier_bounds hx hy
  rw [work_difference,abs_mul,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

variable (M Y Z : ℝ) {b a A T B D : ℝ} {φ : Scalar}

def workSlope (u A : ℝ) := 19/16 * Real.exp A + work u * (Real.exp A * A)

def workRate (W : Set X) (B D u A : ℝ) :=
  sheetRate W B D (workSlope u A) (work u * Real.exp A)

theorem work_rate (hb : 0 ≤ b) (ha : 0 ≤ a) (hl : 1 < l) (hu : 1 ≤ u)
    (t : Envelope φ B D) (h : Support Y Z (tsupport φ) A T) :
    Varies (Icc l u) (fun x => (field M Y Z b a x).reversible φ)
      (workRate (tsupport φ) B D u A) := by
  have hA := h.phase_nonneg
  have hH := work_nonneg hu
  simp only [reversible_eq]
  refine integrated_sheet_rate M (g := fun x => (field M Y Z b a x).press) t hl
    (by unfold workSlope; positivity) (by positivity) ?_ ?_
  · intro x hx
    have hpt := point_continuous M (hl.trans_le hx.1)
    refine Continuous.mul ?_ (t.test.smooth.continuous.comp hpt)
    change Continuous (field M Y Z b a x).press
    rw [(sheet_identities M Y Z hb ha x).1,Shock.sample,show
      (Shock.flow (Shock.profile (wave x) Y Z) (M-(wave x).Q) (wave x)).press = _
        from funext (Shock.press _ _ _)]
    exact continuous_const.mul ((Shock.profile (wave x) Y Z).smooth.continuous.comp hpt)
  intro p hp
  have hs := projected_phase Y Z h p hp
  simp only [Varies]
  refine ⟨⟨by unfold workSlope; positivity,fun x hx y hy => ?_⟩,fun x hx => ?_⟩
  · have h₁ := hl.trans_le hx.1
    have h₂ := hl.trans_le hy.1
    rw [press_law M Y Z hb ha h₁,press_law M Y Z hb ha h₂]
    refine (product_bound (work_slope h₁.le h₂.le)
      (amplitude_slope hs h₁.le h₂.le) (amplitude_bound hs h₁.le)
      (work_bound h₂.le hy.2)).trans_eq ?_
    unfold workSlope
    ring
  have h₁ := hl.trans_le hx.1
  rw [press_law M Y Z hb ha h₁,abs_mul]
  exact mul_le_mul (work_bound h₁.le hx.2) (amplitude_bound hs h₁.le) (abs_nonneg _) hH

end

end Kasumi.Drive.Heating
end

#print axioms Kasumi.Drive.Heating.window
#print axioms Kasumi.Drive.Heating.layers
#print axioms Kasumi.Drive.Heating.visc_density
#print axioms Kasumi.Drive.Heating.visc_eq
#print axioms Kasumi.Drive.Heating.visc
#print axioms Kasumi.Drive.Heating.sheet_identities
#print axioms Kasumi.Drive.Heating.surfaces
#print axioms Kasumi.Drive.Heating.slip_density
#print axioms Kasumi.Drive.Heating.shock_density
#print axioms Kasumi.Drive.Heating.support
#print axioms Kasumi.Drive.Heating.projected_phase
#print axioms Kasumi.Drive.Heating.exp_bound
#print axioms Kasumi.Drive.Heating.inverse_slope
#print axioms Kasumi.Drive.Heating.amplitude_bound
#print axioms Kasumi.Drive.Heating.amplitude_slope
#print axioms Kasumi.Drive.Heating.amplitude_eq
#print axioms Kasumi.Drive.Heating.heat_bound
#print axioms Kasumi.Drive.Heating.heat_slope
#print axioms Kasumi.Drive.Heating.compression
#print axioms Kasumi.Drive.Heating.work_eq
#print axioms Kasumi.Drive.Heating.press_law
#print axioms Kasumi.Drive.Heating.reversible_eq
#print axioms Kasumi.Drive.Heating.point_continuous
#print axioms Kasumi.Drive.Heating.shock_law
#print axioms Kasumi.Drive.Heating.slip_rate
#print axioms Kasumi.Drive.Heating.shock_control
#print axioms Kasumi.Drive.Heating.shock_rate
#print axioms Kasumi.Drive.Heating.work_difference
#print axioms Kasumi.Drive.Heating.multiplier_bounds
#print axioms Kasumi.Drive.Heating.work_nonneg
#print axioms Kasumi.Drive.Heating.work_bound
#print axioms Kasumi.Drive.Heating.work_slope
#print axioms Kasumi.Drive.Heating.work_rate
