import RealCenterQuery
import ConditionPolyTargets

/-! Signed and degenerate thresholds, with the same data and schedule as the free report. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

open Buried Buried.Hermite PressureScan BuriedFV
variable {a : Range} {o : PressureScan.Data} {S : List Band}
variable {x l u t K c : ℝ} {A B : Train a} {H : List ℝ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable (h : Basis o a) (he : Extremes o S l u) (w : Schedule a H)
variable {grid : List ℚ} {η : ℚ} {r : Summary} {R : ℚ}

theorem price_lower (ht : 0≤t) (h : Basis o a) (he : Extremes o S l u) (x : ℝ) :
    0≤price o a t l u x := by
  obtain ⟨hl,hv⟩ := broad_factor h he ht
  have hm : valueAt o a t u≤valueAt o a t l := decreasing hl (ordered he) hv
  exact add_nonneg (div_nonneg (sub_nonneg.mpr hm) (by norm_num)) (abs_nonneg _)

include h he w in
theorem physical_decision (hw : H.sum=o.t) (hr : broadSolve o S grid η=some (some r)) (R : ℚ) :
    Classification (Physical D g y₀ α L hL (Conforms (a:=a) D g y₀ α o S) H) R (query hr R) := by
  obtain ⟨x,_,hp⟩ := optimal_train D g y₀ α L hL h he w
  have ht := (allowed_time w).1
  by_cases hR : R<0
  · apply order_facts hp
    rw [query,dif_pos hR]
    exact (show (R:ℝ)<0 by exact_mod_cast hR).trans_le (price_lower ht h he x)
  have h₀ := not_lt.mp hR
  by_cases hv : 0<amount o
  · exact positive D g y₀ α L hL h he w hw hv hr h₀
  apply order_facts hp
  have hz : slopeAt o a H.sum=0 :=
    le_antisymm (by rw [hw,←amount_cast h]; exact_mod_cast not_lt.mp hv) (broad_factor h he ht).2
  have heq : price o a H.sum l u x=0 := by
    unfold slopeAt at hz
    simp only [price,risk,best,valueAt,Hermite.heat,hz,zero_div,add_zero,sub_self,
      show ∀ b:ℝ, b-(b+b)/2=0 by intro b; ring,abs_zero]
  rw [query,dif_neg hR,dif_neg hv,heq]
  split
  · next hy => exact (show (R:ℝ)=0 by exact_mod_cast hy).symm
  next hy => exact (show (0:ℝ)<R by exact_mod_cast lt_of_le_of_ne h₀ (Ne.symm hy))

theorem polynomial_bands (hr : broadSolve o S grid η=some (some r)) :
    ∃ a, Basis o a ∧ r.finding.yes=true ∧
      Guarantee D g y₀ α L hL o grid η r (Conforms (a:=a) D g y₀ α o S) ∧
      ∀ R : ℚ, Classification (Physical D g y₀ α L hL (Conforms (a:=a) D g y₀ α o S)
        (qSteps (course o grid))) R (query hr R) := by
  obtain ⟨a,h,hy,hg⟩ := broad_total D g y₀ α L hL hr
  obtain ⟨A,ha⟩ := hg.consistent.mp hy
  obtain ⟨l,u,he⟩ := extrema_of D g y₀ α h ha
  exact ⟨a,h,hy,hg,physical_decision D g y₀ α L hL h he hg.schedule hg.time hr⟩

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.price_lower
#print axioms Kasumi.Condition.RealCenter.physical_decision
#print axioms Kasumi.Condition.RealCenter.polynomial_bands
