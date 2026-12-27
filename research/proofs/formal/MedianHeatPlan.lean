import MedianHeatCompare
import MedianHeatMinimax

/-! The exact sign comparison applies to physical energy budgets. The sign is computed before any report arrives. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
open Transfer.Compact.Packet
variable (I : Input 0) (hi : I.ok=true) (ht : 0<I.time)
variable {E : ℚ}

theorem scaled_sign {o : Ordering} (hs : 0<s) (hh : compares o x (2*y/s)) :
    compares o (s*(x/2)) y := by
  cases o <;> simp only [compares] at hh ⊢
  · rw [lt_div_iff₀ hs] at hh
    linarith only [hh]
  · rw [eq_div_iff hs.ne'] at hh
    linarith only [hh]
  rw [div_lt_iff₀ hs] at hh
  linarith only [hh]

theorem ratio_valid (h : I.ok=true) : 0<((ratio I.lo I.hi:ℚ):ℝ) := by
  rw [ratio_cast]
  exact ratio_pos (open_domain I h)

theorem reach_valid (hd : 0≤δ) : ((reach δ:ℚ):ℝ)∈Icc (0:ℝ) (1/2) := by
  rw [reach_cast]
  obtain ⟨hl,hr,_⟩ := reach_bounds (Rat.cast_nonneg (K:=ℝ) |>.mpr hd)
  exact ⟨hl,hr⟩

def verdict (hi : I.ok=true) (δ E : ℚ) (hd : 0≤δ) :=
  result (ratio I.lo I.hi) (reach δ) (2*E/amplitude I.lo I.hi I.time)
    (ratio_valid I hi) (reach_valid hd)

def allowance (I : Input 0) (δ : ℚ) := risk I.lo I.hi I.time δ

include ht hi in
theorem verdict_spec (hd : 0≤δ) (E : ℚ) :
    compares (verdict I hi δ E hd) (allowance I δ) E := by
  have hv := result_spec (ratio_valid I hi) (reach_valid hd) (2*E/amplitude I.lo I.hi I.time)
  have hs : 0<amplitude (I.lo:ℝ) I.hi I.time :=
    div_pos (mul_pos (by norm_num) (Rat.cast_pos.mpr ht))
      (sub_pos.mpr (open_domain I hi))
  unfold verdict allowance risk error
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,amp_cast] at hv
  rw [ratio_cast,reach_cast] at hv
  exact scaled_sign hs hv

def pass (hi : I.ok=true) (δ E : ℚ) := if hd : 0≤δ then
  decide (verdict I hi δ E hd≠.gt) else false

include ht hi in
theorem pass_spec (hd : 0≤δ) :
    pass I hi δ E=true ↔ allowance I δ≤(E:ℝ) := by
  rw [pass,dif_pos hd,decide_eq_true_eq]
  exact (outcome_valid (verdict_spec I hi ht hd E)).1

open Kasumi.BuriedFV
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
  {J : List ℝ}

include ht hi in
theorem decision (hd : 0≤δ) (hs : Schedule (domain I hi) J) (hJ : (I.time:ℝ)=J.sum) :
    (pass I hi δ E=true ↔ Lobe.solves D g y₀ α L hL (domain I hi) 2 J δ E) ∧
    (pass I hi δ E=true ↔ sixMedian D g y₀ α L hL (domain I hi) J δ E) := by
  have hv := Rat.cast_nonneg (K:=ℝ) |>.mpr hd
  rw [pass_spec I hi ht hd,allowance,joint_exact D g y₀ α L hL (open_domain I hi) hs hv,
    median_joint_exact D g y₀ α L hL (open_domain I hi) hs hv,hJ]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.scaled_sign
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.ratio_valid
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.reach_valid
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.verdict_spec
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.pass_spec
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.decision
