import GrainExchangeCorners
import GrainExchangeCounter

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! The counterexample uses the actual six samples of an oblate spheroid
on the 3×1×1 mesh. In cell-centre coordinates the transverse dimensions
clamp to zero and the longitudinal dimension is interpolated without
clamping. All collapsed corner packets but one per x-side have zero weight. -/

def diskArm (q : Slot) : ℝ :=
  (if q.2 then 1 else -1) * (if q.1=0 then 1/32 else 3/8)
def diskSite (q : Point Unit) : V := (7/4:ℝ) • unit 0 + arm bead q.2
def diskFrac (q : Point Unit) : V := (diskSite q 0 - 1) • unit 0
def diskIndex (_ : Point Unit) (c : Corner) : Three := if c.1 then 2 else 1

theorem bead_shape (q : Slot) :
    shape bead (unit q.1) = (if q.1=0 then bead.c else bead.a) • unit q.1 := by
  unfold shape
  change _ + ((bead.c-bead.a)*dot (unit 0) (unit q.1)) • unit 0 = _
  rw [comm,dot_axis]
  by_cases h : q.1 = 0
  · rw [h,if_pos rfl,show unit 0 0 = 1 from rfl,mul_one,← add_smul,add_sub_cancel]
  · have hz : unit 0 q.1 = 0 := if_neg h
    rw [hz,mul_zero,zero_smul,add_zero,if_neg h]

theorem bead_arm (q : Slot) : arm bead q = diskArm q • unit q.1 := by
  have hr : 0 < Real.sqrt (3/5) := by positivity
  rw [arm,bead_shape,smul_smul]
  congr 1
  unfold lengthFactor diskArm
  simp only [bead]
  split_ifs <;> field_simp <;> ring

theorem bead_extent : 0 < bead.c ∧ bead.c < bead.a ∧ bead.a < 1/2 := by
  have hr : 0 < Real.sqrt (3/5) := by positivity
  have h : Real.sqrt (3/5) ^ 2 = 3/5 := Real.sq_sqrt (by norm_num)
  refine ⟨bead.pole,div_lt_div_of_pos_right (by norm_num) hr,?_⟩
  change (3/8:ℝ)/Real.sqrt (3/5) < 1/2
  rw [div_lt_iff₀ hr]
  nlinarith

theorem disk_hot (q : Point Unit) : diskSite q 0 = 2 - hot q := by
  rw [diskSite,bead_arm]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,unit,diskArm,hot,shift]
  by_cases h : q.2.1=0
  · cases hh : q.2.2 <;> norm_num [h]
  · norm_num [h,Ne.symm h]

theorem disk_inside (q : Point Unit) :
    1 < diskSite q 0 ∧ diskSite q 0 < 2 ∧
      ∀ d : Axis, d ≠ 0 → |diskSite q d| < 1/2 := by
  rw [disk_hot]
  have h := hot_range q
  refine ⟨by linarith,by linarith,?_⟩
  intro d hd
  rw [diskSite,bead_arm]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,unit,if_neg hd,diskArm]
  split_ifs <;> norm_num [abs_lt]

theorem disk_cube (q : Point Unit) : InCube (diskFrac q) := by
  intro d
  simp only [diskFrac,disk_hot,Pi.smul_apply,smul_eq_mul,unit]
  have h := hot_range q
  split <;> constructor <;> linarith

theorem disk_trilinear (i : Three) (q : Point Unit) :
    (trilinear diskIndex diskFrac disk_cube).w i q = lineCase.map.w i q := by
  change _ = lineWeight i q
  fin_cases i <;>
    simp +decide [trilinear,diskIndex,diskFrac,disk_hot,unit,cornerWeight,side,
      Fintype.sum_prod_type,Fintype.sum_bool,lineWeight] <;> ring

theorem disk_reversal :
    let L : ℝ := 4194304
    let d := charged lineCase (upLoad lineCase L)
    let A := distributed lineCase.map (trial lineCase (pulse L) 0 d 1)
    Rounding L (fun _ _ => true) 0 A A ticks ∧
      floorPay lineCase (pulse L) 0 d 1 = (1737/32)/L^2 ∧
      0 < depositLoss lineCase (pulse L) 0 A ∧
      depositLoss lineCase (pulse L) 0 (decode L ticks) = -(72/L^2) := by
  dsimp only
  rw [ticks_diagonal]
  have h : (0:ℝ) < 4194304 := by norm_num
  exact ⟨line_rounding h,line_floor _,line_ideal h,rounded_injection _⟩

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.bead_shape
#print axioms Kasumi.GrainExchange.bead_arm
#print axioms Kasumi.GrainExchange.bead_extent
#print axioms Kasumi.GrainExchange.disk_hot
#print axioms Kasumi.GrainExchange.disk_inside
#print axioms Kasumi.GrainExchange.disk_cube
#print axioms Kasumi.GrainExchange.disk_trilinear
#print axioms Kasumi.GrainExchange.disk_reversal
