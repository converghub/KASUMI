import CubicWindowExecutable

/-! Certified rational bracketing for possibly irrational extrema. The lower endpoint is infeasible and the upper endpoint is feasible at every precision. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {mode : Bool} {δ ε ξ : ℚ}

def broadB (mode : Bool) : ℚ := if mode then 1/32 else 1/16

theorem broad_span (mode : Bool) : spanBy mode (broadB mode:ℝ)=1/16 := by
  cases mode <;> norm_num [spanBy,broadB]

theorem broad_yes (mode : Bool) (hd : 0<δ) : accepts mode δ (broadB mode)=true := by
  rw [accepts_exact,Allows,broad_span]
  exact ⟨Rat.cast_pos.mpr hd,_,cubic_monic _,broad_budget _⟩

theorem zero_no (mode : Bool) (hd : 0<δ) : accepts mode δ 0=false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨_,ha⟩ := (accepts_exact ..).mp he
  have hp := span_pos mode (Rat.cast_pos (K:=ℝ) |>.mpr hd)
  have hz : spanBy mode ((0:ℚ):ℝ)=0 := by cases mode <;> simp [spanBy]
  unfold Allows at ha
  rw [hz] at ha
  rcases le_total (spanBy mode (δ:ℝ)) (1/2) with hl|hl
  · have hu := hard_floor ha hp (by linarith only [hl])
    have ht := mul_pos hp (show 0<1-spanBy mode (δ:ℝ) by linarith only [hl])
    linarith only [hu,ht]
  have hu := (long_iff hl).mp ha
  norm_num at hu

def narrow (mode : Bool) (δ : ℚ) (I : ℚ × ℚ) :=
  let c := (I.1+I.2)/2
  if accepts mode δ c then (I.1,c) else (c,I.2)

def bracket (mode : Bool) (δ : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0,broadB mode)
  | j+1 => narrow mode δ (bracket mode δ j)

theorem bracket_valid (mode : Bool) (hd : 0<δ) (j : ℕ) :
    accepts mode δ (bracket mode δ j).1=false ∧
    accepts mode δ (bracket mode δ j).2=true ∧
    (bracket mode δ j).2-(bracket mode δ j).1=broadB mode/2^j := by
  induction j with
  | zero => exact ⟨zero_no mode hd,broad_yes mode hd,by simp [bracket]⟩
  | succ j ih =>
    obtain ⟨hl,hu,hw⟩ := ih
    have ht : broadB mode/2^(j+1)=(broadB mode/2^j)/2 := by rw [pow_succ];field_simp
    rw [bracket,narrow,ht,←hw]
    split
    · rename_i he
      exact ⟨hl,he,by ring⟩
    rename_i he
    exact ⟨Bool.eq_false_iff.mpr he,hu,by ring⟩

theorem bracket_exact (mode : Bool) (hm : 0<m) (hd : 0<δ) (j : ℕ) :
    ¬Solvable mode m (δ:ℝ) ((bracket mode δ j).1:ℝ) ∧
    Solvable mode m (δ:ℝ) ((bracket mode δ j).2:ℝ) ∧
    (bracket mode δ j).2-(bracket mode δ j).1=broadB mode/2^j := by
  rw [←exact_solver hm hd,←exact_solver hm hd]
  obtain ⟨hl,hu,hw⟩ := bracket_valid mode hd j
  exact ⟨by simp [hl],hu,hw⟩

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.broad_span
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.broad_yes
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.zero_no
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.bracket_valid
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.bracket_exact
