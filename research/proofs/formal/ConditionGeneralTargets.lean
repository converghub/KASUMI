import ConditionGeneralQuery

/-! A posteriori upper bounds and exact three-way minimax threshold decisions for arbitrary polynomial bands, without a connectivity assumption. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
theorem ask_any (h : Basis o a) (he : Extremes o S l u) (ht : 0≤(o.t:ℝ))
    (hr : broadSolve o S grid η=some (some r)) (R : ℚ) :
    Says (risk o a o.t l u) R (askAny hr R).outcome := by
  obtain ⟨hl,hv⟩ := broad_factor h he ht
  have hm : valueAt o a o.t u≤valueAt o a o.t l := decreasing hl (ordered he) hv
  have hn : 0≤risk o a o.t l u := div_nonneg (sub_nonneg.mpr hm) (by norm_num)
  have hc : risk o a o.t l u=((amount o:ℝ)/l-(amount o:ℝ)/u)/2 := by
    rw [amount_cast h]
    unfold risk valueAt slopeAt Hermite.heat
    ring
  rw [askAny]
  split
  · rename_i hR
    exact (show (R:ℝ)<0 by exact_mod_cast hR).trans_le hn
  rename_i hR
  have h₀ := not_lt.mp hR
  split
  · rename_i hd
    rw [hc]
    refine (says_gap (by exact_mod_cast hd : (0:ℝ)<amount o)
      (by exact_mod_cast h₀) hl (hl.trans_le (ordered he))).mp ?_
    have hy := resumed (located_result hr) (div_nonneg (mul_nonneg (by norm_num : (0:ℚ)≤2) h₀) hd.le) he
    simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] at hy
    exact hy
  rename_i hd
  have hy : (amount o:ℝ)=0 := le_antisymm (by exact_mod_cast not_lt.mp hd)
    (by rwa [amount_cast h])
  rw [hy,zero_div,zero_div,sub_self,zero_div] at hc
  rw [hc]
  split
  · rename_i hz
    exact (show (R:ℝ)=0 by exact_mod_cast hz).symm
  exact (show (0:ℝ)<R by exact_mod_cast lt_of_le_of_ne h₀ (Ne.symm ‹_›))


theorem broad_targets (hr : broadSolve o S grid η=some (some r)) :
    ∃ a, Basis o a ∧ r.finding.yes=true ∧
    Guarantee D g y₀ α L hL o grid η r (Conforms (a:=a) D g y₀ α o S) ∧
    ∀ R : ℚ, Classification (Attain D g y₀ α L hL (Conforms (a:=a) D g y₀ α o S)
        (qSteps (course o grid))) R (askAny hr R).outcome := by
  obtain ⟨a,h,hy,hg⟩ := broad_total D g y₀ α L hL hr
  obtain ⟨A,ha⟩ := hg.consistent.mp hy
  obtain ⟨l,u,he⟩ := extrema_of D g y₀ α h ha
  have ht := allowed_time hg.schedule
  rw [hg.time] at ht
  refine ⟨a,h,hy,hg,fun R => ?_⟩
  have hh := nonlinear_optimal D g y₀ α L hL h he hg.schedule
  rw [hg.time] at hh
  exact order_facts hh (ask_any h he ht.1 hr R)

end Kasumi.Condition
#print axioms Kasumi.Condition.ask_any
#print axioms Kasumi.Condition.broad_targets
