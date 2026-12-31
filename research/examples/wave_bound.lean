import wave_bound_network

/-! Composition of all twelve blocks for the full state of each constituent. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

open General.Axial

def seedCap (R A E : ℚ) : Nine :=
  (Gas.entries R A E).join ((Sheets.entries R).join (Shears.entries R))

def fullCap (R A E : ℚ) : Nine :=
  { (seedCap R A E).adjust (distanceCap R) (Network.loadCap R A E) (Network.heatCap R A E)
    with energy := Thermal.energyCap R A E }

def inputCap (R A E : ℚ) : Budget :=
  let work := (Network.speedCap R A E).times (Network.loadCap R A E)
  ((Sheets.inputCap R).plus (work.plus (Network.heatCap R A E))).plus Heating.supplyCap

def transferCap (R A E : ℚ) : Budget :=
  let rel := Network.relativeCap R A E
  (fixed 2).plus (rel.plus rel)

variable {R A E : ℚ} {M Y Z b a : ℝ} {p : X}

theorem seed (h : Point R A E M Y Z b a p) (c : Bool) (i : Species) :
    Material R p (fun x => (Onset.seed (wave x) M Y Z b a).field c i) (seedCap R A E) := by
  rcases i with ((_ | i) | i)
  · exact (Gas.material h c).joinL _
  · exact ((Sheets.material h c i).joinL _).joinR _
  · exact ((Shears.material h (Shears.slope h i) (Shears.modulus i.1)).joinR _).joinR _

theorem seed_input (h : Point R A E M Y Z b a p) (c : Bool) (i : Species) :
    Good R (fun x => (Onset.seed (wave x) M Y Z b a).input c p i) (Sheets.inputCap R) := by
  rcases i with ((_ | i) | i)
  · exact (Sheets.input h c true).zero
  · exact Sheets.input h c i
  · exact (Sheets.input h c true).zero

theorem seed_transfer (h : Point R A E M Y Z b a p) (c : Bool) (i j : Species) (r : Axis) :
    Good R (fun x => (Onset.seed (wave x) M Y Z b a).transfer c p i j r) (fixed 2) := by
  have hz : Good R (fun _ => (0 : ℝ)) (fixed 2) := Good.number (by norm_num)
  rcases i with ((_ | i) | i) <;> rcases j with ((_ | j) | j) <;>
    first | exact hz | exact Sheets.transfer h c i j r

theorem material (h : Point R A E M Y Z b a p) (c : Bool) (i : Species) :
    Material R p (fun x => (field M Y Z b a x).field c i) (fullCap R A E) := by
  have hw := (seed h c i).adjust
    (v := fun x => M - (wave x).Q)
    (F := fun x => load Onset.weight (Onset.seed (wave x) M Y Z b a) c i)
    (H := fun x => source Onset.weight receiver (Onset.seed (wave x) M Y Z b a) c i)
    h.distance (Network.load_good h c i) (Network.source_good h c i)
  exact ⟨hw.density,hw.velocity,Thermal.energy h c i,hw.pressure,hw.flux,
    hw.deformation,hw.stored,hw.viscosity,hw.stress⟩

theorem input (h : Point R A E M Y Z b a p) (c : Bool) (i : Species) :
    Good R (fun x => (field M Y Z b a x).input c p i) (inputCap R A E) :=
  ((seed_input h c i).add (((Network.absolute h c i).mul
    (Network.load_good h c i)).add (Network.source_good h c i))).add (Heating.supply b M p R i)

theorem transfer (h : Point R A E M Y Z b a p) (c : Bool) (i j : Species) (r : Axis) :
    Good R (fun x => (field M Y Z b a x).transfer c p i j r) (transferCap R A E) := by
  have hv := (Network.relative h c j).sub (Network.relative h c i)
  refine ((seed_transfer h c i j r).add (hv.whenTrue (r = 0))).congr ?_
  intro x _
  change _ = (Onset.seed (wave x) M Y Z b a).transfer c p i j r +
    (if r = 0 then 1*(speed (Onset.seed (wave x) M Y Z b a) c p j -
      speed (Onset.seed (wave x) M Y Z b a) c p i) else 0)
  rw [one_mul,sub_sub_sub_cancel_right]

end Kasumi.Drive.Bound

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

open General.Axial Validation.Moving

/-- Supremum across all material, input, entropy and reaction entries. -/
def output (R A E : ℚ) : Budget :=
  let s := fullCap R A E
  let pair := (Thermal.entropyCap R A E).join (transferCap R A E)
  let ext := s.stress.join ((inputCap R A E).join pair)
  let mech := s.deformation.join (s.stored.join (s.viscosity.join ext))
  let temp := s.energy.join (s.pressure.join (s.flux.join mech))
  s.density.join (s.velocity.join temp)

variable {R A E : ℚ} {M Y Z b a : ℝ} {p : X}

/-- Both cell extensions, all strengths in the interval, all eleven species. -/
theorem state (h : Point R A E M Y Z b a p) (c : Bool) :
    Good R (fun x => bulk (field M Y Z b a x) c p) (output R A E) := by
  apply Good.pi
  intro i
  have hs := material h c i
  refine hs.density.prod ?_
  refine (Good.pi hs.velocity).prod ?_
  refine hs.energy.prod (hs.pressure.prod ?_)
  refine (Good.pi hs.flux).prod ?_
  refine (Good.pi fun j => Good.pi (hs.deformation j)).prod ?_
  refine hs.stored.prod ?_
  refine (Good.pi fun j => Good.pi (hs.viscosity j)).prod ?_
  refine (Good.pi fun j => Good.pi (hs.stress j)).prod ?_
  refine (input h c i).prod ?_
  refine (Thermal.entropy h c i).prod ?_
  exact Good.pi fun j => Good.pi (transfer h c i j)

end Kasumi.Drive.Bound

/-! Uniform controls with no unknown solution-dependent input. The final maxima with
zero also cover the empty observation window. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

open Metric Validation.Moving

def gain (R A E : ℚ) : ℚ := max 0 (output R A E).slope

def jump (R A E : ℚ) : ℚ := 2 * max 0 (output R A E).value

def cubeGain (R : ℚ) : ℚ := gain R (phaseCap R) (roundedExp (phaseCap R))

def cubeJump (R : ℚ) : ℚ := jump R (phaseCap R) (roundedExp (phaseCap R))

variable {R A E : ℚ} {M Y Z b a c r : ℝ} {W : Set X}

theorem in_strengths (hl : 1 < c-r) (hu : c+r ≤ (R : ℝ)) {x : ℝ}
    (hx : x ∈ closedBall c r) : x ∈ strengths R := by
  rw [Real.closedBall_eq_Icc] at hx
  exact ⟨hl.trans_le hx.1,hx.2.trans hu⟩

theorem gain_nonneg (R A E : ℚ) : 0 ≤ (gain R A E : ℝ) := by
  simp [gain]

theorem jump_nonneg (R A E : ℚ) : 0 ≤ (jump R A E : ℝ) := by
  simp [jump]

theorem state_rate {p : X} (h : Point R A E M Y Z b a p) (i : Bool) {x y : ℝ}
    (hx : x ∈ strengths R) (hy : y ∈ strengths R) :
    dist (bulk (field M Y Z b a x) i p) (bulk (field M Y Z b a y) i p) ≤
      (gain R A E : ℝ) * dist x y := by
  rw [dist_eq_norm_sub,Real.dist_eq]
  exact ((state h i).rate x hx y hy).trans
    (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (le_max_right _ _)) (abs_nonneg _))

theorem state_spread {p : X} (h : Point R A E M Y Z b a p) (i j : Bool)
    {x : ℝ} (hx : x ∈ strengths R) :
    dist (bulk (field M Y Z b a x) i p) (bulk (field M Y Z b a x) j p) ≤
      (jump R A E : ℝ) := by
  rw [dist_eq_norm_sub]
  refine (norm_sub_le _ _).trans ((add_le_add ((state h i).mag x hx)
    ((state h j).mag x hx)).trans ?_)
  rw [← two_mul,jump,Rat.cast_mul,Rat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (le_max_right _ _)) (by norm_num)

/-- WP49 controls for any forward window with a certified phase envelope. -/
theorem controls (h : ∀ p ∈ W, Point R A E M Y Z b a p)
    (hr : 0 ≤ r) (hl : 1 < c-r) (hu : c+r ≤ (R : ℝ)) :
    Drive.Controls M Y Z b a c r W (gain R A E) (jump R A E) := by
  have hc := in_strengths hl hu (mem_closedBall_self hr)
  exact ⟨gain_nonneg _ _ _,jump_nonneg _ _ _,
    fun p hp i _ hx => state_rate (h p hp) i (in_strengths hl hu hx) hc,
    fun p hp i j => state_spread (h p hp) i j hc⟩

/-- The default coefficients use only the rational cube radius. -/
theorem cube_controls (h : Cube R M Y Z b a W)
    (hr : 0 ≤ r) (hl : 1 < c-r) (hu : c+r ≤ (R : ℝ)) :
    Drive.Controls M Y Z b a c r W (cubeGain R) (cubeJump R) :=
  controls (fun _ hp => h.point hp (roundedExp_ge (by unfold phaseCap; positivity))) hr hl hu

/-- With a real radius S, use its natural ceiling as a common rational input. -/
theorem rounded_controls {S : ℝ} (hs : 1 ≤ S) (hm : |M| ≤ S) (hy : |Y| ≤ S)
    (hz : |Z| ≤ S) (hb : |b| ≤ S) (ha : |a| ≤ S)
    (ht : ∀ p ∈ W, 0 ≤ p 0) (hp : ∀ p ∈ W, ∀ i, |p i| ≤ S)
    (hr : 0 ≤ r) (hl : 1 < c-r) (hu : c+r ≤ S) :
    Drive.Controls M Y Z b a c r W (cubeGain ⌈S⌉₊) (cubeJump ⌈S⌉₊) := by
  have hw : S ≤ ((⌈S⌉₊ : ℚ) : ℝ) := by simpa using Nat.le_ceil S
  exact cube_controls ⟨hs.trans hw,hm.trans hw,hy.trans hw,hz.trans hw,hb.trans hw,
    ha.trans hw,ht,fun p h i => (hp p h i).trans hw⟩ hr hl (hu.trans hw)

end Kasumi.Drive.Bound

#print axioms Kasumi.Drive.Bound.seed
#print axioms Kasumi.Drive.Bound.seed_input
#print axioms Kasumi.Drive.Bound.seed_transfer
#print axioms Kasumi.Drive.Bound.material
#print axioms Kasumi.Drive.Bound.input
#print axioms Kasumi.Drive.Bound.transfer
#print axioms Kasumi.Drive.Bound.state
#print axioms Kasumi.Drive.Bound.in_strengths
#print axioms Kasumi.Drive.Bound.gain_nonneg
#print axioms Kasumi.Drive.Bound.jump_nonneg
#print axioms Kasumi.Drive.Bound.state_rate
#print axioms Kasumi.Drive.Bound.state_spread
#print axioms Kasumi.Drive.Bound.controls
#print axioms Kasumi.Drive.Bound.cube_controls
#print axioms Kasumi.Drive.Bound.rounded_controls
