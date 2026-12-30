import ImpactGermRange
import ImpactGermFill

/-! For either sign of mass flux there is a single missing energy.
Its volume comes from the downstream state and its entropy from the
upstream state. The point can be computed without the caloric law. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Coupled PhaseAffine Set

def mixed (l r : Body) (x : X) (ν : Vec) (D a b : ℝ) :=
  if 0 ≤ rate l x ν D then (volume r x,a) else (volume l x,b)

def inletVolume (l r : Body) (x : X) (ν : Vec) (D : ℝ) :=
  if 0 ≤ rate l x ν D then volume l x else volume r x

def outletEntropy (l : Body) (x : X) (ν : Vec) (D a b : ℝ) :=
  if 0 ≤ rate l x ν D then b else a

def outletEnergy (l r : Body) (x : X) (ν : Vec) (D : ℝ) :=
  if 0 ≤ rate l x ν D then r.e x else l.e x

def required (l r : Body) (x : X) (ν : Vec) (D q : ℝ) :=
  outletEnergy l r x ν D - q / |rate l x ν D|

variable {l r : Body} {x : X} {ν : Vec} {D a b g q : ℝ} {u v : Caloric}

theorem mixed_positive (h : SolidFront l r x ν D u a b) : 0 < (mixed l r x ν D a b).1 := by
  unfold mixed
  split
  · exact inv_pos.mpr h.right.density
  exact inv_pos.mpr h.left.density

theorem outlet_value (h : SolidFront l r x ν D u a b) :
    u.U (mixed l r x ν D a b).1 (outletEntropy l x ν D a b) = outletEnergy l r x ν D := by
  unfold mixed outletEntropy outletEnergy
  split
  · exact h.right.energy.symm
  exact h.left.energy.symm

theorem orientation (h : SolidFront l r x ν D u a b) (hs : a ≠ b)
    (hv : volume l x ≠ volume r x) :
    inletVolume l r x ν D ≠ (mixed l r x ν D a b).1 ∧
    (mixed l r x ν D a b).2 < outletEntropy l x ν D a b := by
  rcases lt_or_gt_of_ne h.crossing with hm|hm
  · have hb := (sub_nonpos.mp (nonpos_of_mul_nonneg_right h.entropy hm)).lt_of_ne hs.symm
    simp only [inletVolume,mixed,outletEntropy,if_neg hm.not_le]
    exact ⟨hv.symm,hb⟩
  have hb := (sub_nonneg.mp (nonneg_of_mul_nonneg_right h.entropy hm)).lt_of_ne hs
  simp only [inletVolume,mixed,outletEntropy,if_pos hm.le]
  exact ⟨hv,hb⟩

theorem mixed_heat (h : SolidFront l r x ν D u a b) :
    heating l r x ν D u a b = |rate l x ν D| *
      (outletEnergy l r x ν D - u.U (mixed l r x ν D a b).1 (mixed l r x ν D a b).2) := by
  rcases lt_or_gt_of_ne h.crossing with hm|hm
  · unfold heating
    simp only [mixed,outletEnergy,if_neg hm.not_le,h.left.energy,abs_of_neg hm]
    ring
  unfold heating
  simp only [mixed,outletEnergy,if_pos hm.le,h.right.energy,abs_of_pos hm]

theorem heat_iff_value (h : SolidFront l r x ν D u a b) (q : ℝ) :
    heating l r x ν D u a b = q ↔
      u.U (mixed l r x ν D a b).1 (mixed l r x ν D a b).2 = required l r x ν D q := by
  have hn := abs_ne_zero.mpr h.crossing
  rw [mixed_heat h,required]
  constructor
  · rintro rfl
    rw [mul_div_cancel_left₀ _ hn,sub_sub_cancel]
  intro he
  rw [he,sub_sub_cancel,mul_div_cancel₀ _ hn]

theorem heat_eq_iff (h : SolidFront l r x ν D u a b) (h' : SolidFront l r x ν D v a b) :
    heating l r x ν D v a b = heating l r x ν D u a b ↔
      v.U (mixed l r x ν D a b).1 (mixed l r x ν D a b).2 =
      u.U (mixed l r x ν D a b).1 (mixed l r x ν D a b).2 := by
  rw [heat_iff_value h',←(heat_iff_value h _).mp rfl]

theorem tuned_mixed (h : SolidFront l r x ν D u a b)
    (ht : Tuned u v (inletVolume l r x ν D) (mixed l r x ν D a b).1
      (mixed l r x ν D a b).2 (outletEntropy l x ν D a b) g) :
    Alternative l r x ν D u v a b ∧ heating l r x ν D v a b = |rate l x ν D| * g := by
  rcases lt_or_gt_of_ne h.crossing with hm|hm
  · simp only [inletVolume,mixed,outletEntropy,if_neg hm.not_le] at ht
    rw [abs_of_neg hm]
    exact backward h hm ht
  simp only [inletVolume,mixed,outletEntropy,if_pos hm.le] at ht
  rw [abs_of_pos hm]
  exact forward h hm ht

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.mixed_positive
#print axioms Kasumi.Impact.Interface.Germ.outlet_value
#print axioms Kasumi.Impact.Interface.Germ.orientation
#print axioms Kasumi.Impact.Interface.Germ.mixed_heat
#print axioms Kasumi.Impact.Interface.Germ.heat_iff_value
#print axioms Kasumi.Impact.Interface.Germ.heat_eq_iff
#print axioms Kasumi.Impact.Interface.Germ.tuned_mixed
