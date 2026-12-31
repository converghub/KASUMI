import wave_bound_delta

/-! The shear contribution to deposited power disappears from a side difference. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

namespace Spread
open General.Axial

def streamGap (R E D : ℚ) := normal R D * E

def loadGap (R E D : ℚ) := 10 * streamGap R E D

def powerGap (R E D : ℚ) := streamGap R E D * max (20 * (R*E)) (16 * R)

structure Event (R A E D : ℚ) (M Y Z b a : ℝ) (p : X) (x : ℝ) : Prop extends
    Point R A E M Y Z b a p where
  valid : x ∈ strengths R
  step : x-1 ≤ D

namespace Event

variable {R A E D : ℚ} {M Y Z b a x : ℝ} {p : X}
variable (h : Event R A E D M Y Z b a p x)

theorem excess (h : Event R A E D M Y Z b a p x) : Excess R D (wave x) :=
  Excess.of_point h.valid h.step

include h

theorem stream :
    Delta (Network.stream (wave x) Y Z true p) (Network.stream (wave x) Y Z false p)
      (streamGap R E D) :=
  h.excess.normal_gap.factor ((Gas.profile h.toPoint).mag x h.valid)

theorem speed_gap (i : Species) :
    Delta (speed (Onset.seed (wave x) M Y Z b a) true p i)
      (speed (Onset.seed (wave x) M Y Z b a) false p i) (streamGap R E D) := by
  rcases i with ((_ | _) | _)
  · refine h.stream.congr ?_
    change _ = (M-(wave x).Q + Network.stream (wave x) Y Z true p) -
      (M-(wave x).Q + Network.stream (wave x) Y Z false p)
    ring
  · exact h.stream.same _
  · exact h.stream.same _

theorem load (i : Species) :
    Delta (Axial.load Onset.weight (Onset.seed (wave x) M Y Z b a) true i p)
      (Axial.load Onset.weight (Onset.seed (wave x) M Y Z b a) false i p)
      (loadGap R E D) := by
  rw [Network.load_identity,Network.load_identity]
  have hk := h.stream.neg.scale (by norm_num : ‖(10:ℝ)‖ ≤ ((10:ℚ):ℝ))
  have hb : (streamGap R E D : ℝ) ≤ (loadGap R E D : ℝ) := by
    rw [loadGap,Rat.cast_mul,Rat.cast_ofNat]
    linarith [h.stream.nonneg]
  rcases i with ((_ | i) | i)
  · refine hk.congr ?_
    let U := Network.stream (wave x) Y Z true p
    let V := Network.stream (wave x) Y Z false p
    change 10*(-U)-10*(-V) =
      (U-3*(wave x).Q-11*((M-(wave x).Q+U)-M)) -
      (V-3*(wave x).Q-11*((M-(wave x).Q+V)-M))
    ring
  · refine (h.stream.widen hb).congr ?_
    simp only [speed,Onset.seed,Flow.overlay,Sum.elim_inl]
    change _ = (_ - 11*((M-(wave x).Q)-M)) - (_ - 11*((M-(wave x).Q)-M))
    ring
  · refine (h.stream.widen hb).congr ?_
    simp only [speed,Onset.seed,Flow.overlay,Sum.elim_inr]
    ring

theorem power_factor :
    ‖10*(Network.stream (wave x) Y Z true p + Network.stream (wave x) Y Z false p)
        - 16*(wave x).Q‖ ≤ ((max (20*(R*E)) (16*R) : ℚ) : ℝ) := by
  have hr : 0 < (wave x).Q := (wave x).Q_pos
  have hu := Network.stream_nonneg (wave x) Y Z true p
  have hv := Network.stream_nonneg (wave x) Y Z false p
  have hf (c : Bool) : Network.stream (wave x) Y Z c p ≤ (R:ℝ)*E := by
    have hb := (Network.stream_good h.toPoint c).mag x h.valid
    rw [Real.norm_of_nonneg (Network.stream_nonneg _ _ _ _ _)] at hb
    simpa [Network.streamCap,times,waveCap,Gas.profileCap] using hb
  rw [Real.norm_eq_abs,abs_sub_le_iff,Rat.cast_max]
  constructor
  · apply le_max_of_le_left
    push_cast
    linarith [hf true,hf false]
  · apply le_max_of_le_right
    push_cast
    linarith [h.excess.cap]

theorem power :
    Delta (Axial.power (speed (Onset.seed (wave x) M Y Z b a) true p) (Onset.weight p))
      (Axial.power (speed (Onset.seed (wave x) M Y Z b a) false p) (Onset.weight p))
      (powerGap R E D) := by
  rw [Network.power_identity,Network.power_identity]
  refine (h.stream.factor h.power_factor).congr ?_
  ring

theorem source (i : Species) :
    Delta (Axial.source Onset.weight receiver (Onset.seed (wave x) M Y Z b a) true i p)
      (Axial.source Onset.weight receiver (Onset.seed (wave x) M Y Z b a) false i p)
      (powerGap R E D) :=
  h.power.whenTrue (i = receiver)

end Event
end Spread

end Kasumi.Drive.Bound

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

namespace Spread
open General.Axial

def densityGap (E D : ℚ) : ℚ := ratio D * E^2

def velocityGap (R E D : ℚ) : ℚ := max (streamGap R E D) 1

def energyGap (R E D : ℚ) : ℚ := max (caloric R D * E^2) 2

def entropyGap (R E D : ℚ) : ℚ := max (entropic R D * E^4) 4

theorem offset : Delta (Slide.offset true) (Slide.offset false) 1 := by
  apply Delta.of_abs
  norm_num [Slide.offset,Slide.sign]

namespace Event

variable {R A E D : ℚ} {M Y Z b a x : ℝ} {p : X}
variable (h : Event R A E D M Y Z b a p x)

include h

theorem density (i : Species) :
    Delta (((field M Y Z b a x).field true i).ρ p)
      (((field M Y Z b a x).field false i).ρ p) (densityGap E D) := by
  have hv : ‖((Shock.profile (wave x) Y Z).a p)⁻¹ ^ 2‖ ≤ ((E^2:ℚ) : ℝ) := by
    simpa only [Gas.profileCap,square,times,pow_two] using
      (Gas.inverse h.toPoint).sq.mag x h.valid
  have ht := h.excess.ratio_gap.factor hv
  rcases i with ((_ | _) | _)
  · refine ht.congr ?_
    change _ = (wave x).R / ((Shock.profile (wave x) Y Z).a p)^2 -
      1 / ((Shock.profile (wave x) Y Z).a p)^2
    rw [inv_pow,div_eq_mul_inv,div_eq_mul_inv]
  · exact ht.same _
  · exact ht.same _

theorem velocity (i : Species) (j : Axis) :
    Delta (((field M Y Z b a x).field true i).v p j)
      (((field M Y Z b a x).field false i).v p j) (velocityGap R E D) := by
  rcases i with ((_ | i) | _)
  · exact ((h.speed_gap gas).maxL 1).whenTrue (j = 0)
  · have hv := offset.maxR (streamGap R E D)
    have hh : Delta (Slide.speed (M-(wave x).Q) true i p)
        (Slide.speed (M-(wave x).Q) false i p) (velocityGap R E D) := by
      refine hv.congr ?_
      unfold Slide.speed
      ring
    exact Delta.branch (j = 0) (hv.same _) (hh.whenTrue (j = 1))
  · exact (h.stream.maxL 1).same _

theorem pressure_gap (i : Species) :
    Delta (((field M Y Z b a x).field true i).pressure p)
      (((field M Y Z b a x).field false i).pressure p) (pressure R D) := by
  rcases i with ((_ | _) | _)
  · exact h.excess.pressure_gap
  · exact h.excess.pressure_gap.same _
  · exact h.excess.pressure_gap.same _

theorem slide_energy (i : Bool) :
    Delta (((field M Y Z b a x).field true (.inl (.inr i))).e p)
      (((field M Y Z b a x).field false (.inl (.inr i))).e p) 2 := by
  rw [Thermal.slide_eq,Thermal.slide_eq]
  have hm := h.toPoint.distance.atan.mag x h.valid
  constructor
  have he : ∀ s : ℝ,
      (Slide.field s true i).e p + PositiveSlide.offsetEnergy s true p -
      ((Slide.field s false i).e p + PositiveSlide.offsetEnergy s false p) =
      -Real.arctan (Slide.distance s p) := by
    intro s
    norm_num [Slide.field,PositiveSlide.offsetEnergy,Slide.offset,Slide.sign]
    ring
  rw [he,norm_neg]
  exact hm

theorem caloric_gap (i : Species) (hi : i ≠ gas) :
    Delta (((field M Y Z b a x).field true i).e p)
      (((field M Y Z b a x).field false i).e p) 2 := by
  rcases i with ((_ | i) | i)
  · exact (hi rfl).elim
  · exact h.slide_energy i
  · rw [Thermal.shear_eq,Thermal.shear_eq]
    exact (h.slide_energy true).same _

theorem energy (i : Species) :
    Delta (((field M Y Z b a x).field true i).e p)
      (((field M Y Z b a x).field false i).e p) (energyGap R E D) := by
  by_cases hi : i = gas
  · subst i
    rw [Thermal.gas_eq,Thermal.gas_eq]
    have hv : ‖((Shock.profile (wave x) Y Z).a p)^2‖ ≤ ((E^2:ℚ) : ℝ) := by
      simpa only [Gas.profileCap,square,times,pow_two] using
        (Gas.profile h.toPoint).sq.mag x h.valid
    exact (h.excess.energy_gap.factor hv).maxL _
  · exact (h.caloric_gap i hi).maxR _

theorem entropy (i : Species) :
    Delta ((field M Y Z b a x).entropy true i p)
      ((field M Y Z b a x).entropy false i p) (entropyGap R E D) := by
  by_cases hi : i = gas
  · subst i
    have hv : ‖((Shock.profile (wave x) Y Z).a p)^4‖ ≤ ((E^4:ℚ) : ℝ) := by
      have hw := (Gas.profile h.toPoint).sq.sq.mag x h.valid
      rw [← pow_mul] at hw
      refine hw.trans_eq ?_
      simp only [Gas.profileCap,square,times]
      congr 1
      ring
    exact (h.excess.entropy_gap.factor hv).maxL _
  · rw [Regular.caloric M Y Z b a true i hi,Regular.caloric M Y Z b a false i hi]
    have hl c := Thermal.lower M Y Z b a h.forward c i hi x
    have hg := (h.caloric_gap i hi).logarithm (hl true) (hl false)
    exact (hg.widen (e := 4) (by norm_num)).maxR _

end Event
end Spread

end Kasumi.Drive.Bound

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

namespace Spread
open General.Axial

def fluxGap (R E D : ℚ) := 1 + (distanceCap R).value * powerGap R E D

def viscosityGap (R E D : ℚ) := (distanceCap R).value * loadGap R E D

def stressGap (R E D : ℚ) := pressure R D + viscosityGap R E D

def inputGap (R A E D : ℚ) :=
  let work := streamGap R E D * (Network.loadCap R A E).value +
    (Network.speedCap R A E).value * loadGap R E D
  2 + (work + powerGap R E D)

def transferGap (R E D : ℚ) := streamGap R E D + streamGap R E D

variable {R A E D : ℚ} {M Y Z b a x : ℝ} {p : X}

theorem seed_flux (q : Shock.Strength) (M Y Z b a : ℝ) (p : X) (i : Species) (j : Axis) :
    Delta (((Onset.seed q M Y Z b a).field true i).q p j)
      (((Onset.seed q M Y Z b a).field false i).q p j) 1 := by
  rcases i with ((_ | _) | _)
  · exact offset.same _
  · exact offset.whenTrue (j = 0)
  · exact offset.same _

theorem seed_viscosity (q : Shock.Strength) (M Y Z b a : ℝ) (p : X) (i : Species) (j k : Axis) :
    ((Onset.seed q M Y Z b a).field true i).τ p j k =
      ((Onset.seed q M Y Z b a).field false i).τ p j k := by
  rcases i with ((_ | _) | _) <;> rfl

theorem deformation (M Y Z b a x : ℝ) (p : X) (i : Species) (j k : Axis) :
    Delta (((field M Y Z b a x).field true i).F p j k)
      (((field M Y Z b a x).field false i).F p j k) 0 := by
  rcases i with ((_ | _) | _) <;> exact Delta.constant _

theorem stored (M Y Z b a x : ℝ) (p : X) (i : Species) :
    Delta (((field M Y Z b a x).field true i).W (((field M Y Z b a x).field true i).F p))
      (((field M Y Z b a x).field false i).W (((field M Y Z b a x).field false i).F p)) 0 := by
  rcases i with ((_ | _) | _) <;> exact Delta.constant _

theorem seed_pair (q : Shock.Strength) (M Y Z b a : ℝ) (p : X) (i j : Species) (r : Axis) :
    (Onset.seed q M Y Z b a).transfer true p i j r =
      (Onset.seed q M Y Z b a).transfer false p i j r := by
  rcases i with ((_ | i) | _) <;> rcases j with ((_ | j) | _) <;> try rfl
  change (Slide.field (M-q.Q) true j).v p r - (Slide.field (M-q.Q) true i).v p r =
    (Slide.field (M-q.Q) false j).v p r - (Slide.field (M-q.Q) false i).v p r
  fin_cases r <;> simp [Slide.field,Slide.speed]

theorem corrected_stress (M Y Z b a x : ℝ) (p : X) (c : Bool) (i : Species) (j k : Axis) :
    ((field M Y Z b a x).field c i).stress p j k =
      ((Onset.seed (wave x) M Y Z b a).field c i).stress p j k -
        if j = 0 ∧ k = 0 then Slide.distance (M-(wave x).Q) p *
          load Onset.weight (Onset.seed (wave x) M Y Z b a) c i p else 0 := by
  let z := Onset.seed (wave x) M Y Z b a
  change (adjust (M-(wave x).Q) (load Onset.weight z c i)
    (source Onset.weight receiver z c i) (z.field c i)).stress p j k = _
  simp only [Bulk.Field.stress,adjust,z]
  ring

namespace Event

variable (h : Event R A E D M Y Z b a p x)

include h

theorem seed_stress (i : Species) (j k : Axis) :
    Delta (((Onset.seed (wave x) M Y Z b a).field true i).stress p j k)
      (((Onset.seed (wave x) M Y Z b a).field false i).stress p j k) (pressure R D) := by
  rcases i with ((_ | i) | _)
  · let f c := Shock.field (Shock.profile (wave x) Y Z) (M - (wave x).Q)
      (Shock.densityScale (wave x) c) (Shock.velocityScale (wave x) c)
      (Shock.energyScale (wave x) c)
    change Delta ((f true).stress p j k) ((f false).stress p j k) _
    simp only [f,Shock.stress]
    exact h.excess.pressure_gap.neg.whenTrue (j = k)
  · change Delta ((Slide.field (M-(wave x).Q) true i).stress p j k)
      ((Slide.field (M-(wave x).Q) false i).stress p j k) _
    rw [Slide.stress,Slide.stress]
    exact h.excess.pressure_gap.same _
  · exact h.excess.pressure_gap.same _

theorem seed_input (i : Species) :
    Delta ((Onset.seed (wave x) M Y Z b a).input true p i)
      ((Onset.seed (wave x) M Y Z b a).input false p i) 2 := by
  rcases i with ((_ | i) | _)
  · exact (h.slide_energy true).same _
  · have hs : ‖-2*Slide.sign i*Slide.drift p‖ ≤ ((2:ℚ) : ℝ) := by
      rw [Real.norm_eq_abs,mul_assoc,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      simpa using mul_le_mul_of_nonneg_left (Sheets.drift h.forward i)
        (by norm_num : (0:ℝ) ≤ 2)
    refine ((offset.scale hs).widen (e := 2) (by norm_num)).congr ?_
    change _ = Slide.supply (M-(wave x).Q) true i p - Slide.supply (M-(wave x).Q) false i p
    unfold Slide.supply
    ring
  · exact (h.slide_energy true).same _

theorem flux (i : Species) (j : Axis) :
    Delta (((field M Y Z b a x).field true i).q p j)
      (((field M Y Z b a x).field false i).q p j) (fluxGap R E D) :=
  (seed_flux (wave x) M Y Z b a p i j).add
    (((h.source i).scale (h.toPoint.distance.mag x h.valid)).whenTrue (j = 0))

theorem viscosity (i : Species) (j k : Axis) :
    Delta (((field M Y Z b a x).field true i).τ p j k)
      (((field M Y Z b a x).field false i).τ p j k) (viscosityGap R E D) := by
  have hv := ((h.load i).scale (h.toPoint.distance.mag x h.valid)).whenTrue (j = 0 ∧ k = 0)
  let z := Onset.seed (wave x) M Y Z b a
  let f := fun c => if j = 0 ∧ k = 0 then Slide.distance (M-(wave x).Q) p *
    Axial.load Onset.weight z c i p else 0
  change Delta ((z.field true i).τ p j k - f true) ((z.field false i).τ p j k - f false) _
  rw [show (z.field true i).τ p j k = (z.field false i).τ p j k from seed_viscosity _ _ _ _ _ _ _ _ _ _]
  exact hv.symm.congr (by dsimp [f,z]; ring)

theorem stress (i : Species) (j k : Axis) :
    Delta (((field M Y Z b a x).field true i).stress p j k)
      (((field M Y Z b a x).field false i).stress p j k) (stressGap R E D) := by
  rw [corrected_stress,corrected_stress]
  exact (h.seed_stress i j k).sub
    (((h.load i).scale (h.toPoint.distance.mag x h.valid)).whenTrue (j = 0 ∧ k = 0))

theorem input (i : Species) :
    Delta ((field M Y Z b a x).input true p i) ((field M Y Z b a x).input false p i)
      (inputGap R A E D) := by
  have hw := (h.speed_gap i).mul (h.load i)
    ((Network.absolute h.toPoint false i).mag x h.valid)
    ((Network.load_good h.toPoint true i).mag x h.valid)
  refine ((h.seed_input i).add (hw.add (h.source i))).congr ?_
  let w := Trigger.path b M (wave x).Q (1/8)
  let s := Carrier.supply Onset.liquid Onset.solid (Ignition.source b M (wave x).Q (1/8) w) i p
  let f := fun c => (Onset.background (wave x) M Y Z b a).input c p i
  change f true - f false = f true + s - (f false + s)
  ring

theorem transfer (i j : Species) (r : Axis) :
    Delta ((field M Y Z b a x).transfer true p i j r)
      ((field M Y Z b a x).transfer false p i j r) (transferGap R E D) := by
  have hv := ((h.speed_gap j).sub (h.speed_gap i)).whenTrue (r = 0)
  let z := Onset.seed (wave x) M Y Z b a
  let f := fun c => if r = 0 then speed z c p j - speed z c p i else 0
  refine hv.congr ?_
  change f true - f false = z.transfer true p i j r + (if r = 0 then
    1*(speed z true p j - speed z true p i) else 0) - (z.transfer false p i j r +
    if r = 0 then 1*(speed z false p j - speed z false p i) else 0)
  simp only [f,z,seed_pair,one_mul,add_sub_add_left_eq_sub]

end Event
end Spread

end Kasumi.Drive.Bound

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

open General.Axial Validation.Moving

namespace Spread

/-- Unclipped gap for all twelve blocks. -/
def side (R A E D : ℚ) : ℚ :=
  let tail := max (entropyGap R E D) (transferGap R E D)
  let ext := max (stressGap R E D) (max (inputGap R A E D) tail)
  let mech := max 0 (max 0 (max (viscosityGap R E D) ext))
  let temp := max (energyGap R E D) (max (pressure R D) (max (fluxGap R E D) mech))
  max (densityGap E D) (max (velocityGap R E D) temp)

/-- Formal value at zero excess. This identity concerns the bound only. -/
theorem side_zero {R : ℚ} (hR : 1 ≤ R) (A E : ℚ) : side R A E 0 = 4 := by
  have hz : normal R 0 = 0 := by
    unfold normal
    rw [mul_zero,min_eq_left (by linarith)]
  norm_num [side,densityGap,ratio,velocityGap,streamGap,hz,energyGap,caloric,pressure,
    fluxGap,powerGap,viscosityGap,loadGap,stressGap,inputGap,entropyGap,entropic,transferGap]

variable {R A E D : ℚ} {M Y Z b a x : ℝ} {p : X}

theorem bulk_gap (h : Event R A E D M Y Z b a p x) :
    Delta (bulk (field M Y Z b a x) true p) (bulk (field M Y Z b a x) false p) (side R A E D) := by
  apply Delta.pi
  intro i
  refine (h.density i).prod ?_
  refine (Delta.pi (h.velocity i)).prod ?_
  refine (h.energy i).prod ((h.pressure_gap i).prod ?_)
  refine (Delta.pi (h.flux i)).prod ?_
  refine (Delta.pi fun j => Delta.pi (deformation M Y Z b a x p i j)).prod ?_
  refine (stored M Y Z b a x p i).prod ?_
  refine (Delta.pi fun j => Delta.pi (h.viscosity i j)).prod ?_
  refine (Delta.pi fun j => Delta.pi (h.stress i j)).prod ?_
  refine (h.input i).prod ?_
  refine (h.entropy i).prod ?_
  exact Delta.pi fun j => Delta.pi (h.transfer i j)

theorem side_bound (h : Event R A E D M Y Z b a p x) (i j : Bool) :
    dist (bulk (field M Y Z b a x) i p) (bulk (field M Y Z b a x) j p) ≤ (side R A E D : ℝ) := by
  have ht := bulk_gap h
  rw [dist_eq_norm_sub]
  cases i <;> cases j
  · exact (ht.same _).bound
  · exact ht.symm.bound
  · exact ht.bound
  · exact (ht.same _).bound

end Spread

/-- Use the better of the magnitude and common-strength estimates. D can be any
rational upper bound for c−1, even when r reaches close to the sonic transition. -/
def refinedJump (R A E D : ℚ) : ℚ := min (jump R A E) (max 0 (Spread.side R A E D))

def refinedCubeJump (R D : ℚ) : ℚ :=
  refinedJump R (phaseCap R) (roundedExp (phaseCap R)) D

variable {R A E D : ℚ} {M Y Z b a c r : ℝ} {W : Set X}

theorem refined_le (R A E D : ℚ) : refinedJump R A E D ≤ jump R A E :=
  min_le_left _ _

theorem refined_controls (h : ∀ p ∈ W, Point R A E M Y Z b a p)
    (hr : 0 ≤ r) (hl : 1 < c-r) (hu : c+r ≤ (R : ℝ)) (hd : c-1 ≤ (D : ℝ)) :
    Drive.Controls M Y Z b a c r W (gain R A E) (refinedJump R A E D) := by
  have hb := controls h hr hl hu
  have hc := in_strengths hl hu (Metric.mem_closedBall_self hr)
  refine ⟨hb.gain,?_,hb.smooth,?_⟩
  · rw [refinedJump,Rat.cast_min]
    exact le_min hb.jump (by simp)
  · intro p hp i j
    rw [refinedJump,Rat.cast_min,Rat.cast_max]
    have he : Spread.Event R A E D M Y Z b a p c := ⟨h p hp,hc,hd⟩
    exact le_min (hb.spread p hp i j) (le_max_of_le_right (Spread.side_bound he i j))

theorem refined_cube_controls (h : Cube R M Y Z b a W)
    (hr : 0 ≤ r) (hl : 1 < c-r) (hu : c+r ≤ (R : ℝ)) (hd : c-1 ≤ (D : ℝ)) :
    Drive.Controls M Y Z b a c r W (cubeGain R) (refinedCubeJump R D) :=
  refined_controls (fun _ hp => h.point hp (roundedExp_ge (by unfold phaseCap; positivity)))
    hr hl hu hd

theorem uniform_cube_controls (h : Cube R M Y Z b a W)
    (hr : 0 ≤ r) (hl : 1 < c-r) (hu : c+r ≤ (R : ℝ)) :
    Drive.Controls M Y Z b a c r W (cubeGain R) (refinedCubeJump R (R-1)) :=
  refined_cube_controls h hr hl hu (by push_cast; linarith)

end Kasumi.Drive.Bound

/-! Exact evaluation in a zero-phase family. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

theorem zero_phase_values :
    gain 2 0 1 = 4384 ∧ jump 2 0 1 = 30241 ∧ refinedJump 2 0 1 1 = 1603 / 3 ∧
    refinedJump 2 0 1 (1/100) = 19 / 3 ∧ refinedJump 2 0 1 (1/1000) = 4 := by
  decide +kernel

/-- A weak wave need not be observed at zero transverse vorticity. It suffices for
the transverse phase to vanish on the observation set. -/
theorem zero_phase_controls {M Y Z b a c r : ℝ} {W : Set X} (h : Cube 2 M Y Z b a W)
    (hz : ∀ p ∈ W, -Z*p 2 + Y*p 3 = 0)
    (hr : 0 ≤ r) (hl : 1 < c-r) (hu : c+r ≤ 2) (hd : c-1 ≤ 1/1000) :
    Drive.Controls M Y Z b a c r W 4384 4 := by
  have hp : ∀ p ∈ W, Point 2 0 1 M Y Z b a p := by
    intro p hw
    exact ⟨h.wide,h.m,h.left,h.right,h.forward p hw,h.coord p hw,
      by rw [hz p hw]; simp,by simp⟩
  have hb := refined_controls hp hr hl (by simpa using hu) (D := 1/1000) (by simpa using hd)
  rw [zero_phase_values.1,zero_phase_values.2.2.2.2] at hb
  simpa only [Rat.cast_ofNat] using hb

theorem transverse_values :
    roundedExp 1 ≤ 3 ∧ gain 2 1 3 = 16064 ∧ jump 2 1 3 = 36641 ∧
    refinedJump 2 1 3 1 = 4801 ∧ refinedJump 2 1 3 (1/100) = 49 ∧
    refinedJump 2 1 3 (1/1000) = 29/5 := by
  decide +kernel

/-- The numerical pair also admits a full spacetime cube and nonzero transverse curl. -/
theorem transverse_controls {M Y Z b a c r : ℝ} {W : Set X} (h : Cube 2 M Y Z b a W)
    (hy : |Y| ≤ 1/4) (hz : |Z| ≤ 1/4)
    (hr : 0 ≤ r) (hl : 1 < c-r) (hu : c+r ≤ 2) (hd : c-1 ≤ 1/1000) :
    Drive.Controls M Y Z b a c r W 16064 (29/5) := by
  have hp : ∀ p ∈ W, Point 2 1 3 M Y Z b a p := by
    intro p hw
    refine ⟨h.wide,h.m,h.left,h.right,h.forward p hw,h.coord p hw,?_,?_⟩
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_neg]
      exact (add_le_add (mul_le_mul hz (h.coord p hw 2) (abs_nonneg _) (by norm_num))
        (mul_le_mul hy (h.coord p hw 3) (abs_nonneg _) (by norm_num))).trans_eq (by norm_num)
    · exact (roundedExp_ge (by norm_num)).trans (Rat.cast_le.mpr transverse_values.1)
  have hb := refined_controls hp hr hl (by simpa using hu) (D := 1/1000) (by simpa using hd)
  rw [transverse_values.2.1,transverse_values.2.2.2.2.2] at hb
  simpa only [Rat.cast_ofNat,Rat.cast_div] using hb

end Kasumi.Drive.Bound


#print axioms Kasumi.Drive.Bound.Spread.Event.excess
#print axioms Kasumi.Drive.Bound.Spread.Event.stream
#print axioms Kasumi.Drive.Bound.Spread.Event.speed_gap
#print axioms Kasumi.Drive.Bound.Spread.Event.load
#print axioms Kasumi.Drive.Bound.Spread.Event.power_factor
#print axioms Kasumi.Drive.Bound.Spread.Event.power
#print axioms Kasumi.Drive.Bound.Spread.Event.source
#print axioms Kasumi.Drive.Bound.Spread.offset
#print axioms Kasumi.Drive.Bound.Spread.Event.density
#print axioms Kasumi.Drive.Bound.Spread.Event.velocity
#print axioms Kasumi.Drive.Bound.Spread.Event.pressure_gap
#print axioms Kasumi.Drive.Bound.Spread.Event.slide_energy
#print axioms Kasumi.Drive.Bound.Spread.Event.caloric_gap
#print axioms Kasumi.Drive.Bound.Spread.Event.energy
#print axioms Kasumi.Drive.Bound.Spread.Event.entropy
#print axioms Kasumi.Drive.Bound.Spread.seed_flux
#print axioms Kasumi.Drive.Bound.Spread.seed_viscosity
#print axioms Kasumi.Drive.Bound.Spread.deformation
#print axioms Kasumi.Drive.Bound.Spread.stored
#print axioms Kasumi.Drive.Bound.Spread.seed_pair
#print axioms Kasumi.Drive.Bound.Spread.corrected_stress
#print axioms Kasumi.Drive.Bound.Spread.Event.seed_stress
#print axioms Kasumi.Drive.Bound.Spread.Event.seed_input
#print axioms Kasumi.Drive.Bound.Spread.Event.flux
#print axioms Kasumi.Drive.Bound.Spread.Event.viscosity
#print axioms Kasumi.Drive.Bound.Spread.Event.stress
#print axioms Kasumi.Drive.Bound.Spread.Event.input
#print axioms Kasumi.Drive.Bound.Spread.Event.transfer
#print axioms Kasumi.Drive.Bound.Spread.side_zero
#print axioms Kasumi.Drive.Bound.Spread.bulk_gap
#print axioms Kasumi.Drive.Bound.Spread.side_bound
#print axioms Kasumi.Drive.Bound.refined_le
#print axioms Kasumi.Drive.Bound.refined_controls
#print axioms Kasumi.Drive.Bound.refined_cube_controls
#print axioms Kasumi.Drive.Bound.uniform_cube_controls
#print axioms Kasumi.Drive.Bound.zero_phase_values
#print axioms Kasumi.Drive.Bound.zero_phase_controls
#print axioms Kasumi.Drive.Bound.transverse_values
#print axioms Kasumi.Drive.Bound.transverse_controls
