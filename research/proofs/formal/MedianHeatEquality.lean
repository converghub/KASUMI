import MedianHeatPacket

/-! A rational interior equality with a non-dyadic optimizer. Bisection restricted to dyadic split values never lands on this exact split. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
open Transfer.Compact.Packet

def equalityInput : Input 0 := ⟨1,2,23057/121,1/128,fun i => Fin.elim0 i⟩

theorem equality_ok : equalityInput.ok=true := by
  rw [Input.ok,decide_eq_true_eq]
  norm_num [equalityInput,Input.clock]

theorem equality_root : splitAt (121/4563) (1/117)=4/39 := by
  have hc : (0:ℝ)<121/4563 := by norm_num
  have hq : (1:ℝ)/117∈Icc (0:ℝ) (1/2) := by norm_num
  apply (single_root hc hq).unique (split_root hc hq)
  norm_num [root,score,secant,kernel,pole,left,right]

theorem equality_risk : risk 2 (23057/121) (1/128) (1/234)=2317651/219211200 := by
  rw [risk,error,show ratio (2:ℝ) (23057/121)=121/4563 by norm_num [ratio],
    show reach (1/234:ℝ)=1/117 by norm_num [reach],peak,equality_root]
  norm_num [amplitude,span,gap,fall,pole]

theorem equality_sign :
    verdict equalityInput equality_ok (1/234) (2317651/219211200) (by norm_num)=.eq := by
  apply (outcome_valid (verdict_spec equalityInput equality_ok
    (by norm_num [equalityInput]) (δ:=1/234) (by norm_num) (2317651/219211200))).2.mpr
  simpa only [allowance,equalityInput,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
    using equality_risk

theorem split_not_dyadic (m j : ℕ) : splitAt (121/4563) (1/117)≠m/(2:ℝ)^j := by
  intro h
  rw [equality_root,div_eq_div_iff (by norm_num) (by positivity)] at h
  have hn : 4*(2:ℕ)^j=m*39 := by exact_mod_cast h
  have hd : 3∣4*(2:ℕ)^j := hn.symm ▸ dvd_mul_of_dvd_right (by decide : 3∣39) m
  rcases Nat.prime_three.dvd_mul.mp hd with hh|hh
  · exact (by decide : ¬3∣4) hh
  exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow hh)

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.equality_ok
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.equality_root
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.equality_risk
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.equality_sign
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.split_not_dyadic
