import RealCenterWindow
import RealCenterMin

/-! Exact rational query for the minimum error attainable by any consistent physical train. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

open Buried Buried.Hermite PressureScan BuriedFV
variable {a : Range} {o : PressureScan.Data} {S : List Band}
variable {x l u t K c : ℝ} {A B : Train a} {H : List ℝ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable (h : Basis o a) (he : Extremes o S l u) (w : Schedule a H)
variable {grid : List ℚ} {η : ℚ} {r : Summary} {R : ℚ}

theorem origin (h : Basis o a) : 0≤(limitsQ o).1 := by
  have hv : (0:ℝ)≤(Cut.br (limitsQ o)).1 := by
    rw [limits_cast o h.model]
    exact (floor_pos a o.n).le.trans (le_max_left _ _)
  exact_mod_cast (show 0≤((limitsQ o).1:ℝ) from hv)

theorem origin_of (hr : broadSolve o S grid η=some (some r)) : 0≤(limitsQ o).1 := by
  obtain ⟨_,_,ha⟩ := broad_built hr
  exact origin ha.base

def query (hr : broadSolve o S grid η=some (some r)) (R : ℚ) : Ordering :=
  if hR : R<0 then .gt
  else if hv : 0<amount o then
    evaluate (matrices o) S (limitsQ o) (R/amount o) (origin_of hr) (located_result hr).possible
      (div_nonneg (not_lt.mp hR) hv.le)
  else if R=0 then .eq else .lt

theorem valid_class {d : Ordering} {F : ℝ → Prop} {x : ℝ} {p q : Prop}
    (ho : F x ↔ p) (hs : (∃ K<x, F K) ↔ q) (hd : Verdict p q d) :
    Classification F x d := by
  refine ⟨hd.improves.trans hs.symm,?_,?_⟩
  · rw [ho,hs]
    rw [←hd.passes,←hd.improves]
    cases d <;> simp
  rw [ho,←hd.passes,not_not]

include h he w
theorem positive (hw : H.sum=o.t) (hv : 0<amount o)
    (hr : broadSolve o S grid η=some (some r)) (hR : 0≤R) :
    Classification (Physical D g y₀ α L hL (Conforms (a:=a) D g y₀ α o S) H) R (query hr R) := by
  have ht := (allowed_time w).1
  rw [hw] at ht
  have hl := (broad_factor h he ht).1
  have hc : 0<slopeAt o a o.t := by rw [←amount_cast h]; exact_mod_cast hv
  have hb := correct (origin_of hr) (located_result hr).possible (div_nonneg hR hv.le) he
  rw [query,dif_neg (not_lt.mpr hR),dif_pos hv]
  refine valid_class ?_ ?_ hb
  · rw [feasible_cost D g y₀ α L hL h he w,hw,FitsCenter,Rat.cast_div,amount_cast h]
    exact exists_congr fun _ => and_congr_right fun hx =>
      (agree hl (hl.trans_le (between_extrema he hx).1) (hl.trans_le (ordered he)) hc
        (show (0:ℝ)≤R by exact_mod_cast hR)).1
  rw [smaller_cost D g y₀ α L hL h he w,hw,Inside,Rat.cast_div,amount_cast h]
  exact exists_congr fun _ => and_congr_right fun hx =>
    (agree hl (hl.trans_le (between_extrema he hx).1) (hl.trans_le (ordered he)) hc
      (show (0:ℝ)≤R by exact_mod_cast hR)).2

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.origin
#print axioms Kasumi.Condition.RealCenter.origin_of
#print axioms Kasumi.Condition.RealCenter.valid_class
#print axioms Kasumi.Condition.RealCenter.positive
