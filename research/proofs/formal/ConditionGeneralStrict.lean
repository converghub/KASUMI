import ConditionGeneralTargets
import ConditionRefine

/-! Precision refinement for disconnected observations. Every strict target available to a real estimator is reached by a finite rational run. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {δ : ℚ} {w : Summary}

theorem again (hr : broadSolve o S grid η=some (some r)) (hd : 0<δ) :
    broadSolve o S grid δ=some (some (broadResult o S grid δ)) := by
  rw [broadSolve] at hr
  split at hr
  · rename_i hw
    split at hr
    · rename_i hp
      obtain ⟨h₁,h₂,h₃,h₄,h₅,_,h₆,h₇⟩ := of_decide_eq_true hw
      have he : ready o grid δ=true := decide_eq_true ⟨h₁,h₂,h₃,h₄,h₅,hd,h₆,h₇⟩
      rw [broadSolve,if_pos he,if_pos hp]
    cases hr
  cases hr

theorem strict_any (hr : broadSolve o S grid η=some (some r)) (hl : (askAny hr R).outcome=.lt) :
    ∃ j, (broadResult o S grid (shrink η j)).joint<R := by
  obtain ⟨a,h,_,_,ht⟩ := broad_targets 0 (fun _ => 0) 0 0 (fun _ => 0) (fun _ => le_rfl) hr
  obtain ⟨K,hK,E,hE⟩ := (ht R).below.mp hl
  obtain ⟨j,hj⟩ := shrink_small (sub_pos.mpr hK) η
  obtain ⟨_,b,hb⟩ := broad_built hr
  have hv := again hr (shrink_range hb.positive j).1
  obtain ⟨c,hc,hyes,hg⟩ := broad_total 0 (fun _ => 0) 0 0 (fun _ => 0) (fun _ => le_rfl) hv
  obtain rfl := same_basis h.model hc.model
  have hs := hg.excess hyes K E hE
  refine ⟨j,?_⟩
  exact_mod_cast hs.trans (by linarith only [hj] : K+(shrink η j:ℝ)<R)

def tightenAny (hr : broadSolve o S grid η=some (some r)) (R : ℚ) :
    Option (ℚ × Summary) :=
  if h : (askAny hr R).outcome=.lt then
    let j := Nat.find (strict_any hr h)
    let δ := shrink η j
    some (δ,broadResult o S grid δ)
  else none

theorem tighten_any_some (hr : broadSolve o S grid η=some (some r)) (R : ℚ) :
    (tightenAny hr R).isSome=true ↔ (askAny hr R).outcome=.lt := by
  rw [tightenAny]
  split <;> simp_all only [Option.isSome_some,Option.isSome_none,Bool.false_eq_true]

theorem tighten_any_spec (hr : broadSolve o S grid η=some (some r))
    (hw : tightenAny hr R=some (δ,w)) :
    0<δ ∧ δ≤η ∧ broadSolve o S grid δ=some (some w) ∧ w.joint<R := by
  rw [tightenAny] at hw
  split at hw
  · rename_i h
    let j := Nat.find (strict_any hr h)
    have hj : (broadResult o S grid (shrink η j)).joint<R := Nat.find_spec (strict_any hr h)
    obtain ⟨hd,he⟩ := Prod.mk.inj (Option.some.inj hw)
    rw [←hd,←he]
    obtain ⟨_,b,hb⟩ := broad_built hr
    obtain ⟨h₀,h₁⟩ := shrink_range hb.positive j
    exact ⟨h₀,h₁,again hr h₀,hj⟩
  contradiction

end Kasumi.Condition
#print axioms Kasumi.Condition.again
#print axioms Kasumi.Condition.strict_any
#print axioms Kasumi.Condition.tighten_any_some
#print axioms Kasumi.Condition.tighten_any_spec
