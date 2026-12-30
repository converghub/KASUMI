import ImpactCylinderRimCuts

/-! Approximants to three binary selection patterns. The gap at the
seam enforces zero slip response for each increment. Every finite
argument gives a C¹ instrument with the required global cap. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


open scoped Topology

def gate (n : ℕ) (x : ℝ) := rise (n*x)
def chooseGate (b : Bool) (n : ℕ) (d y : ℝ) :=
  if b then gate n (d-y) else gate n (y-d)
def splitMask (b : Bool) (n : ℕ) (y : ℝ) :=
  gate n (1-y) * chooseGate b n cutLow y + gate n (y-1) * chooseGate b n cutHigh y
def leftMask (n : ℕ) (y : ℝ) := gate n (1-y)

theorem gate_on {x : ℝ} (hx : 0 < x) : ∀ᶠ n : ℕ in atTop, gate n x = 1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/x)
  exact (eventually_ge_atTop m).mono fun n hn =>
    rise_after ((div_le_iff₀ hx).mp (hm.le.trans (Nat.cast_le.mpr hn)))

theorem gate_off (n : ℕ) {x : ℝ} (hx : x ≤ 0) : gate n x = 0 :=
  rise_before (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx)

theorem choose_smooth (b : Bool) (n : ℕ) (d : ℝ) : ContDiff ℝ 1 (chooseGate b n d) := by
  cases b
  · exact rise_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact rise_smooth.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

theorem split_smooth (b : Bool) (n : ℕ) : ContDiff ℝ 1 (splitMask b n) :=
  ((rise_smooth.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).mul
    (choose_smooth b n cutLow)).add
    ((rise_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      (choose_smooth b n cutHigh))

theorem left_smooth (n : ℕ) : ContDiff ℝ 1 (leftMask n) :=
  rise_smooth.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

theorem choose_range (b : Bool) (n : ℕ) (d y : ℝ) :
    chooseGate b n d y ∈ Icc (0:ℝ) 1 := by
  cases b <;> exact rise_range _

theorem split_range (b : Bool) (n : ℕ) (y : ℝ) : splitMask b n y ∈ Icc (0:ℝ) 1 := by
  have h (x d : ℝ) : gate n x * chooseGate b n d y ∈ Icc (0:ℝ) 1 := by
    have ht : gate n x ∈ Icc (0:ℝ) 1 := rise_range _
    obtain ⟨hp,hq⟩ := choose_range b n d y
    exact ⟨mul_nonneg ht.1 hp,mul_le_one₀ ht.2 hp hq⟩
  unfold splitMask
  rcases le_total y 1 with hy|hy
  · rw [gate_off n (sub_nonpos.mpr hy),zero_mul,add_zero]
    exact h _ _
  rw [gate_off n (sub_nonpos.mpr hy),zero_mul,zero_add]
  exact h _ _

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.gate_on
#print axioms Kasumi.Impact.Atlas.Cylinder.gate_off
#print axioms Kasumi.Impact.Atlas.Cylinder.choose_smooth
#print axioms Kasumi.Impact.Atlas.Cylinder.split_smooth
#print axioms Kasumi.Impact.Atlas.Cylinder.left_smooth
#print axioms Kasumi.Impact.Atlas.Cylinder.choose_range
#print axioms Kasumi.Impact.Atlas.Cylinder.split_range
