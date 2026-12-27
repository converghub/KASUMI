import ConditionRefine

/-! Executable strict synthesis. An impossible strict cap returns none, including equality with the exact minimax price. If returned, the new estimate also preserves the original excess target. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open BuriedFV

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {f : Device}
variable {grid : List ℚ} {η : ℚ}
variable {l u : ℝ} {r : Summary} {R : ℚ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {δ : ℚ} {w : Summary}

def tighten (hr : compute o P grid η=some r) (hy : r.finding.yes=true) (R : ℚ) :
    Option (ℚ × Summary) :=
  if h : (enquire hr hy R).outcome=.lt then
    let j := Nat.find (strict_fits hr hy h)
    let δ := shrink η j
    some (δ,make o P grid δ)
  else none

theorem tighten_some (hr : compute o P grid η=some r) (hy : r.finding.yes=true) (R : ℚ) :
    (tighten hr hy R).isSome=true ↔ (enquire hr hy R).outcome=.lt := by
  rw [tighten]
  split <;> simp_all only [Option.isSome_some,Option.isSome_none,Bool.false_eq_true]

theorem tighten_spec (hr : compute o P grid η=some r) (hy : r.finding.yes=true)
    (hw : tighten hr hy R=some (δ,w)) :
    0<δ ∧ δ≤η ∧ compute o P grid δ=some w ∧ w.finding.yes=true ∧ w.joint<R := by
  rw [tighten] at hw
  split at hw
  · rename_i h
    let j := Nat.find (strict_fits hr hy h)
    have hj : (make o P grid (shrink η j)).joint<R := Nat.find_spec (strict_fits hr hy h)
    obtain ⟨hd,he⟩ := Prod.mk.inj (Option.some.inj hw)
    rw [←hd,←he]
    obtain ⟨_,b,hb⟩ := built hr
    obtain ⟨h₀,h₁⟩ := shrink_range hb.positive j
    have hh := refine_enabled hr hb.base h₀
    obtain ⟨a,ha,_,hg⟩ := total 0 (fun _ => 0) 0 0 (fun _ => 0) (fun _ => le_rfl) hr
    obtain rfl := same_basis ha.model hb.base.model
    exact ⟨h₀,h₁,by rw [compute,if_pos (restart hr h₀)],
      (consistency hh 0 (fun _ => 0) 0 0).mpr (hg.consistent.mp hy),hj⟩
  contradiction

theorem synthesize_prefix (hr : compute (plain o) P grid η=some r) (hy : r.finding.yes=true)
    (R : ℚ) :
    ∃ a, Basis o a ∧ Okay a P ∧
    ((tighten hr hy R).isSome=true ↔ ∃ K<(R:ℝ), Attain D g y₀ α L hL
      (a:=a) (MeasuredPrefix D g y₀ α o P) (qSteps (course o grid)) K) ∧
    ∀ δ w, tighten hr hy R=some (δ,w) → 0<δ ∧ δ≤η ∧ w.joint<R ∧
      Guarantee D g y₀ α L hL o grid δ w (MeasuredPrefix (a:=a) D g y₀ α o P) := by
  obtain ⟨a,h,hp,_,hq⟩ := prefix_targets D g y₀ α L hL hr hy
  refine ⟨a,h,hp,(tighten_some hr hy R).trans (hq R).below,fun δ w hw => ?_⟩
  obtain ⟨h₀,h₁,h₂,_,h₃⟩ := tighten_spec hr hy hw
  obtain ⟨b,hb,_,hg⟩ := prefix_total D g y₀ α L hL h₂
  obtain rfl := same_basis h.model hb.model
  exact ⟨h₀,h₁,h₃,hg⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.tighten_some
#print axioms Kasumi.Condition.tighten_spec
#print axioms Kasumi.Condition.synthesize_prefix
