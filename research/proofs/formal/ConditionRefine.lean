import ConditionTargets

/-! For each strictly attainable error cap, repeated precision refinement must eventually deliver a rational six-component report strictly below that cap. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {δ : ℚ}

def shrink (η : ℚ) (j : ℕ) := η/(2:ℚ)^(2^j-1)

theorem shrink_range (hη : 0<η) (j : ℕ) : 0<shrink η j ∧ shrink η j≤η := by
  unfold shrink
  exact ⟨by positivity,div_le_self hη.le (one_le_pow₀ (by norm_num))⟩

theorem shrink_small {z : ℝ} (hz : 0<z) (η : ℚ) : ∃ j, (shrink η j:ℝ)<z := by
  have ht : Filter.Tendsto (fun j : ℕ => 2^j-1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun j => Nat.le_sub_one_of_lt Nat.lt_two_pow_self) Filter.tendsto_id
  have hh := ((Filter.Tendsto.const_div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)) (η:ℝ)).comp ht).eventually_lt_const hz
  obtain ⟨j,hj⟩ := hh.exists
  exact ⟨j,by simpa [shrink,Function.comp_def] using hj⟩

theorem same_basis {b : Range} (ha : On o a) (hb : On o b) : a=b := by
  have h₁ := ha.1.symm.trans hb.1
  have h₂ := ha.2.symm.trans hb.2
  cases a
  cases b
  simp_all

theorem restart (hr : compute o P grid η=some r) (hδ : 0<δ) :
    prepare o P grid δ=true := by
  rw [compute] at hr
  split at hr
  · rename_i hp
    obtain ⟨hw,hm⟩ := of_decide_eq_true hp
    obtain ⟨h₁,h₂,h₃,h₄,h₅,_,h₆,h₇⟩ := of_decide_eq_true hw
    exact decide_eq_true ⟨decide_eq_true ⟨h₁,h₂,h₃,h₄,h₅,hδ,h₆,h₇⟩,hm⟩
  contradiction

theorem refine_enabled (hr : compute o P grid η=some r) (h : Basis o a) (hδ : 0<δ) :
    Enabled o P grid δ a := by
  obtain ⟨b,hb⟩ := enabled (restart hr hδ)
  exact same_basis hb.base.model h.model ▸ hb

theorem strict_fits (hr : compute o P grid η=some r) (hy : r.finding.yes=true)
    (hl : (enquire hr hy R).outcome=.lt) :
    ∃ j, (make o P grid (shrink η j)).joint<R := by
  obtain ⟨a,h,_,hh,ht⟩ := direct_targets 0 (fun _ => 0) 0 0 (fun _ => 0) (fun _ => le_rfl) hr hy
  obtain ⟨A,hA⟩ := hh.consistent.mp hy
  obtain ⟨K,hK,E,hE⟩ := (ht R).below.mp hl
  obtain ⟨j,hj⟩ := shrink_small (sub_pos.mpr hK) η
  obtain ⟨_,b,hb⟩ := built hr
  have hv := refine_enabled hr h (shrink_range hb.positive j).1
  have hs := any hv 0 (fun _ => 0) 0 0 (fun _ => 0) (fun _ => le_rfl) hA K E hE
  refine ⟨j,?_⟩
  exact_mod_cast hs.trans (by linarith only [hj] : K+(shrink η j:ℝ)<R)

end Kasumi.Condition
#print axioms Kasumi.Condition.shrink_range
#print axioms Kasumi.Condition.shrink_small
#print axioms Kasumi.Condition.same_basis
#print axioms Kasumi.Condition.restart
#print axioms Kasumi.Condition.refine_enabled
#print axioms Kasumi.Condition.strict_fits
