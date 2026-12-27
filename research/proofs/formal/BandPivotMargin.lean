import BandGauge

/-! Exact minimum displacement of the auxiliary response for a
prescribed lower bound on the scalar pivot. -/
noncomputable section
namespace Kasumi.BandPivot
open BandGauge
variable {α d γ B β : ℝ}

def least (d α B γ : ℝ) := max 0 ((γ*B-d)/α)

theorem minimal (ha : 0<α) :
    least d α B γ ≤ β ↔ 0≤β ∧ γ*B≤d+α*β := by
  rw [least,max_le_iff,div_le_iff₀ ha,mul_comm β,sub_le_iff_le_add',add_comm]

theorem value (ha : 0<α) (d B γ : ℝ) :
    d + α*least d α B γ = max d (γ*B) := by
  rcases le_total (γ*B) d with h|h
  · have hh : (γ*B-d)/α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ha.le
    simp [least,max_eq_left hh,max_eq_left h]
  have hh := div_nonneg (sub_nonneg.mpr h) ha.le
  rw [least,max_eq_right hh,mul_div_cancel₀ _ (ne_of_gt ha),max_eq_right h]
  ring

theorem safe (ha : 0<α) (hB : 0<B) (hg : 0<γ) (d : ℝ) :
    0≤least d α B γ ∧ γ*B≤d+α*least d α B γ ∧ 0<d+α*least d α B γ := by
  rw [value ha]
  exact ⟨le_max_left ..,le_max_right ..,lt_of_lt_of_le (mul_pos hg hB) (le_max_right ..)⟩

theorem no_move (ha : 0<α) :
    least d α B γ=0 ↔ γ*B≤d := by
  rw [le_antisymm_iff,minimal ha]
  simp [least,le_max_iff]

theorem branch (ha : 0<α) (g B γ : ℝ) :
    (least (B-g) α B γ, (B-g)+α*least (B-g) α B γ) =
      if 0<g-(1-γ)*B then ((g-(1-γ)*B)/α,γ*B) else (0,B-g) := by
  rw [value ha]
  split
  · rename_i h
    have hh : 0≤γ*B-(B-g) := by linarith only [h]
    rw [least,max_eq_right (div_nonneg hh ha.le),max_eq_right (by linarith only [hh] : B-g≤γ*B)]
    congr 2
    ring
  rename_i h
  have hh : γ*B≤B-g := by linarith only [not_lt.mp h]
  rw [(no_move ha).mpr hh,max_eq_left hh]

end Kasumi.BandPivot
#print axioms Kasumi.BandPivot.minimal
#print axioms Kasumi.BandPivot.value
#print axioms Kasumi.BandPivot.safe
#print axioms Kasumi.BandPivot.no_move
#print axioms Kasumi.BandPivot.branch
