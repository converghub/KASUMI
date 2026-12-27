import RealCenterLoss

/-! Closed form with the constant regime up to the harmonic mean, and a strictly positive cost of realizability beyond. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

open Buried Buried.Hermite PressureScan BuriedFV
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {A : Train pairRange} {c x y z K : ℝ} {k v : ℚ}

theorem best_on_gap {s : ℝ} (hs : s∈Set.Icc (0:ℝ) 2) (K : ℝ) :
    (∃ x, (x∈Set.Icc (486:ℝ) 490 ∧ s≤|x-488|) ∧ loss x≤K) ↔
    max (2/2205) (108/(488-s)-108/490)≤K := by
  rw [max_le_iff]
  constructor
  · rintro ⟨x,⟨hx,hf⟩,hk⟩
    refine ⟨?_,loss_floor hs hx hf hk⟩
    rw [exact_loss] at hk
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hk
  rintro ⟨ha,hb⟩
  by_cases hn : s≤1/122
  · refine ⟨488-1/122,⟨by norm_num,by norm_num;exact hn.trans (le_abs_self _)⟩,?_⟩
    rw [exact_loss]
    norm_num
    exact ha
  have hd : 488/2205≤108/(488-s) := by
    rw [le_div_iff₀ (show 0<488-s by linarith only [hs.2])]
    linarith only [not_le.mp hn]
  refine ⟨488-s,⟨by constructor <;> linarith only [hs.1,hs.2],?_⟩,?_⟩
  · rw [sub_right_comm,sub_self,zero_sub,abs_neg]
    exact le_abs_self _
  rw [exact_loss,abs_of_nonneg (sub_nonneg.mpr hd)]
  linarith only [hb]

theorem scheduled : Schedule pairRange [tripleData.t] := by
  constructor <;> norm_num [tripleData,pair_window]

theorem ordinary (hv : v∈Set.Icc (0:ℚ) 2) (K : ℝ) :
    Attain D g y₀ α L hL (MeasuredPrefix (a:=pairRange) D g y₀ α tripleData [gauge v])
      [tripleData.t] K ↔ 2/2205≤K := by
  have hh := nonlinear_optimal D g y₀ α L hL (plain_basis triple_basis) (gauge_ends hv) scheduled K
  rw [gauge_equiv,List.sum_singleton,risk,triple_value,triple_value] at hh
  norm_num at hh
  exact hh

theorem restricted (hv : v∈Set.Icc (0:ℚ) 2) (K : ℝ) :
    Physical D g y₀ α L hL (MeasuredPrefix (a:=pairRange) D g y₀ α tripleData [gauge v])
      [tripleData.t] K ↔ max (2/2205) (108/(488-(v:ℝ))-108/490)≤K := by
  rw [←gauge_equiv,feasible_cost D g y₀ α L hL (plain_basis triple_basis) (gauge_ends hv) scheduled K,
    List.sum_singleton]
  simp_rw [product_gap hv.1]
  exact best_on_gap ⟨by exact_mod_cast hv.1,by exact_mod_cast hv.2⟩ K

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.best_on_gap
#print axioms Kasumi.Condition.RealCenter.scheduled
#print axioms Kasumi.Condition.RealCenter.ordinary
#print axioms Kasumi.Condition.RealCenter.restricted
