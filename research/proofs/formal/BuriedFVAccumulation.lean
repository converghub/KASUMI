import BuriedFVPowers

/-! Accumulate the cubic and fifth-power terms once per step. The mixed-moment inequality controls all interactions, including nonuniform lists with repeated zero steps. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

def remainder (X : List ℝ) := (X.map correction).sum
def growth (X : List ℝ) := (X.map (fun x => 1+correction x)).prod
def adjustment (X : List ℝ) := 2/3*P X 3+2/5*P X 5
def transfer (X : List ℝ) := (X.map pair).prod
def lower (X : List ℝ) := transfer X*(1+adjustment X)
def upper (X : List ℝ) := transfer X*(1+adjustment X+X.sum*P X 5)

variable {X : List ℝ} {x : ℝ}
variable (w : Small X)
include w
theorem transfer_pos : 0 < transfer X := by
  induction X with
  | nil => simp [transfer]
  | cons x X ih =>
    rw [transfer,List.map_cons,List.prod_cons]
    exact mul_pos (pair_pos (w.nonneg x List.mem_cons_self) (point w List.mem_cons_self))
      (ih (drop_head w))

theorem accumulate :
    1+remainder X ≤ growth X ∧ (1-remainder X)*growth X ≤ 1 := by
  induction X with
  | nil => simp [growth,remainder]
  | cons x X ih =>
    have hv := drop_head w
    obtain ⟨h1,h2⟩ := ih hv
    have h0 := correction_nonneg (w.nonneg _ List.mem_cons_self) (point w List.mem_cons_self)
    have hn : 0 ≤ remainder X := List.sum_nonneg (List.forall_mem_map.mpr
      fun y hy => correction_nonneg (hv.nonneg y hy) (point hv hy))
    have hg : 0 ≤ growth X := by linarith only [hn,h1]
    have hr : remainder (x::X) = correction x+remainder X := by simp [remainder]
    have hp : growth (x::X) = (1+correction x)*growth X := by simp [growth]
    rw [hr,hp]
    constructor
    · linarith only [h1,mul_le_mul_of_nonneg_left h1 h0,mul_nonneg h0 hn]
    linarith only [h2,mul_nonneg (sq_nonneg (correction x)) hg,
      mul_nonneg (mul_nonneg h0 hn) hg]

theorem remainder_bounds :
    adjustment X ≤ remainder X ∧ remainder X ≤ adjustment X + 1/2*P X 6 ∧
      remainder X ≤ 7/10*P X 3 := by
  have he : (X.map localPoly).sum = adjustment X := by
    unfold localPoly adjustment P
    rw [List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_left]
  rw [←he]
  unfold P remainder
  rw [←List.sum_map_mul_left,←List.sum_map_mul_left,←List.sum_map_add]
  refine ⟨List.sum_le_sum (fun x hx => correction_lower (w.nonneg x hx) (point w hx)),
    List.sum_le_sum (fun x hx => ?_),List.sum_le_sum (fun x hx =>
      correction_coarse (w.nonneg x hx) (point w hx))⟩
  linarith only [correction_upper (w.nonneg x hx) (point w hx)]

theorem growth_bound :
    1+adjustment X ≤ growth X ∧ growth X ≤ 1+adjustment X+X.sum*P X 5 := by
  obtain ⟨hl,hu,hc⟩ := remainder_bounds w
  obtain ⟨hf,hh⟩ := accumulate w
  have hr : 0 ≤ remainder X := le_trans (by
    unfold adjustment; have h3 := Pnonneg w 3; have h5 := Pnonneg w 5; positivity) hl
  have hs : remainder X ≤ 1/50 := by
    have ht := (Pbound w 2).trans (pow_le_pow_left₀ (List.sum_nonneg w.nonneg) w.upper 3)
    linarith only [hc,ht]
  have hp : growth X ≤ 1+remainder X+1/2*(P X 3)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-remainder X by linarith only [hs])
    apply hh.trans
    linarith only [pow_le_pow_left₀ hr hc 2,
      mul_le_mul_of_nonneg_right hs (sq_nonneg (P X 3))]
  exact ⟨by linarith only [hl,hf],
    by linarith only [hp,hu,Pcauchy w 2,Pnext w 5]⟩

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.transfer_pos
#print axioms Kasumi.BuriedFV.accumulate
#print axioms Kasumi.BuriedFV.remainder_bounds
#print axioms Kasumi.BuriedFV.growth_bound
