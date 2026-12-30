import ImpactRailMach

/-! Material labels are measured in the incoming reference configuration.
At time zero the positive half-space is already compressed.  A triangular
map gives continuous forward and inverse coordinates even on the shock. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Set Filter
open scoped Topology

structure ParticleData where
  D : ℝ
  m : ℝ
  A : ℝ → ℝ
  H : ℝ → ℝ → ℝ
  compression : 1 < m
  positive : ∀ y, 0 < A y
  axial_cont : Continuous A
  shear_cont : Continuous (fun p : ℝ × ℝ => H p.1 p.2)

def squeeze (m s : ℝ) := if s ≤ 0 then s else s / m

theorem continuous_squeeze (m : ℝ) : Continuous (squeeze m) := by
  unfold squeeze
  apply Continuous.if_le <;> first | fun_prop | (intro x h; rw [h,zero_div])

theorem squeeze_nonpos {m : ℝ} (hm : 0 < m) (s : ℝ) :
    squeeze m s ≤ 0 ↔ s ≤ 0 := by
  rw [squeeze]
  split
  · rfl
  rw [div_le_iff₀ hm,zero_mul]

theorem squeeze_zero {m : ℝ} (hm : 0 < m) (s : ℝ) :
    squeeze m s = 0 ↔ s = 0 := by
  rw [squeeze]
  split
  · rfl
  rw [div_eq_iff hm.ne',zero_mul]

theorem unsqueeze {m : ℝ} (hm : 0 < m) (s : ℝ) :
    squeeze m⁻¹ (squeeze m s) = s := by
  rw [squeeze]
  simp only [squeeze_nonpos hm]
  by_cases h : s ≤ 0
  · rw [if_pos h,squeeze,if_pos h]
  rw [if_neg h,squeeze,if_neg h,div_inv_eq_mul,div_mul_cancel₀ _ hm.ne']

variable (p : ParticleData) (t : ℝ) (Y : Vec)

def chartPoint (t : ℝ) (v : Vec) : X := ![t,v 0,v 1,v 2]

def crossingLabel := Y 0 + p.A (Y 1) * t
def crossingSide := if crossingLabel p t Y ≤ 0 then false else true
def track : Vec :=
  ![p.D * t + squeeze p.m (crossingLabel p t Y),Y 1,Y 2 + p.H t (Y 1)]
def retrace (x : Vec) : Vec :=
  ![squeeze p.m⁻¹ (x 0 - p.D * t) - p.A (x 1) * t,x 1,x 2 - p.H t (x 1)]

theorem track_level :
    level (Curved.shock p.D) (chartPoint t (track p t Y)) = squeeze p.m (crossingLabel p t Y) :=
  add_sub_cancel_left _ _

theorem track_side :
    level (Curved.shock p.D) (chartPoint t (track p t Y)) ≤ 0 ↔ crossingLabel p t Y ≤ 0 := by
  rw [track_level,squeeze_nonpos (zero_lt_one.trans p.compression)]

theorem track_front :
    level (Curved.shock p.D) (chartPoint t (track p t Y)) = 0 ↔ crossingLabel p t Y = 0 := by
  rw [track_level,squeeze_zero (zero_lt_one.trans p.compression)]

theorem crossing_time :
    level (Curved.shock p.D) (chartPoint t (track p t Y)) = 0 ↔ t = -(Y 0) / p.A (Y 1) := by
  rw [track_front,crossingLabel,eq_div_iff (p.positive (Y 1)).ne',mul_comm t]
  constructor <;> intro h <;> linarith only [h]

theorem crossing_continuous :
    Continuous (fun w : ℝ × Vec => crossingLabel p w.1 w.2) := by
  unfold crossingLabel
  exact ((continuous_apply 0).comp continuous_snd).add
    ((p.axial_cont.comp ((continuous_apply 1).comp continuous_snd)).mul continuous_fst)

theorem track_continuous : Continuous (fun w : ℝ × Vec => track p w.1 w.2) := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact (continuous_const.mul continuous_fst).add
      ((continuous_squeeze p.m).comp (crossing_continuous p))
  · change Continuous (fun w : ℝ × Vec => w.2 1)
    fun_prop
  exact ((continuous_apply 2).comp continuous_snd).add
    (p.shear_cont.comp (continuous_fst.prodMk ((continuous_apply 1).comp continuous_snd)))

theorem retrace_continuous : Continuous (fun w : ℝ × Vec => retrace p w.1 w.2) := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact ((continuous_squeeze p.m⁻¹).comp
      (show Continuous (fun w : ℝ × Vec => w.2 0 - p.D * w.1) by fun_prop)).sub
      ((p.axial_cont.comp ((continuous_apply 1).comp continuous_snd)).mul continuous_fst)
  · change Continuous (fun w : ℝ × Vec => w.2 1)
    fun_prop
  exact ((continuous_apply 2).comp continuous_snd).sub
    (p.shear_cont.comp (continuous_fst.prodMk ((continuous_apply 1).comp continuous_snd)))

theorem retrace_track : retrace p t (track p t Y) = Y := by
  funext j
  fin_cases j <;> simp [retrace,track,unsqueeze (zero_lt_one.trans p.compression),crossingLabel]

theorem track_retrace : track p t (retrace p t Y) = Y := by
  have hi := unsqueeze (inv_pos.mpr (zero_lt_one.trans p.compression)) (Y 0 - p.D * t)
  rw [inv_inv] at hi
  funext j
  fin_cases j <;> simp [retrace,track,crossingLabel,hi]

def trackHomeo : Vec ≃ₜ Vec where
  toFun := track p t
  invFun := retrace p t
  left_inv := retrace_track p t
  right_inv := track_retrace p t
  continuous_toFun := (track_continuous p).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (retrace_continuous p).comp (continuous_const.prodMk continuous_id)

theorem track_bijective : Function.Bijective (track p t) := (trackHomeo p t).bijective

theorem track_image (S : Set ℝ) :
    track p t '' {Y : Vec | Y 1 ∈ S} = {x : Vec | x 1 ∈ S} := by
  ext x
  constructor
  · rintro ⟨Y,hY,rfl⟩
    exact hY
  intro hx
  exact ⟨retrace p t x,hx,track_retrace p t x⟩

theorem track_unique (S : Set ℝ) (x : Vec) (hx : x 1 ∈ S) :
    ∃! Y : Vec, Y 1 ∈ S ∧ track p t Y = x :=
  ⟨retrace p t x,⟨hx,track_retrace p t x⟩,fun _ hY =>
    (track_bijective p t).1 (hY.2.trans (track_retrace p t x).symm)⟩

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.continuous_squeeze
#print axioms Kasumi.Impact.Atlas.Rail.squeeze_nonpos
#print axioms Kasumi.Impact.Atlas.Rail.squeeze_zero
#print axioms Kasumi.Impact.Atlas.Rail.unsqueeze
#print axioms Kasumi.Impact.Atlas.Rail.track_level
#print axioms Kasumi.Impact.Atlas.Rail.track_side
#print axioms Kasumi.Impact.Atlas.Rail.track_front
#print axioms Kasumi.Impact.Atlas.Rail.crossing_time
#print axioms Kasumi.Impact.Atlas.Rail.crossing_continuous
#print axioms Kasumi.Impact.Atlas.Rail.track_continuous
#print axioms Kasumi.Impact.Atlas.Rail.retrace_continuous
#print axioms Kasumi.Impact.Atlas.Rail.retrace_track
#print axioms Kasumi.Impact.Atlas.Rail.track_retrace
#print axioms Kasumi.Impact.Atlas.Rail.track_bijective
#print axioms Kasumi.Impact.Atlas.Rail.track_image
#print axioms Kasumi.Impact.Atlas.Rail.track_unique
