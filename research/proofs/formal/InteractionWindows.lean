import InteractionParabolas

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open BuriedFV (lower_admits upper_admits copies copied_sum)
variable {l h q r : ℝ} {k m N : ℕ}
variable (s : Instant a) {v : Channels} {d : ℝ}
variable {c : Channels} {e z : ℝ}

def startD (N k m : ℕ) (c : Channels) (e : ℝ) :=
  max (fixedExcess a k m + a.lo-1)
    (max ((together c-e)/spreadScale s) (rootLo (spreadScale s) N (contrast c+e)))
def endD (N k m : ℕ) (c : Channels) (e : ℝ) :=
  min (fixedExcess a k m + a.hi-1)
    (min ((together c+e)/spreadScale s) (rootHi (spreadScale s) N (contrast c+e)))
def targetD (k m : ℕ) (c : Channels) (e : ℝ) := contrast c-e-spreadScale s*baseContrast a k m

def fromD (N k m : ℕ) (c : Channels) (e : ℝ) (right : Bool) :=
  if right then max (startD s N k m c e)
    (fixedExcess a k m + rootHi (spreadScale s) 1 (targetD s k m c e))
  else startD s N k m c e

def toD (N k m : ℕ) (c : Channels) (e : ℝ) (right : Bool) :=
  if right then endD s N k m c e
  else min (endD s N k m c e)
    (fixedExcess a k m + rootLo (spreadScale s) 1 (targetD s k m c e))

theorem front_window :
    d ∈ Icc (startD s N k m c e) (endD s N k m c e) ↔
    Admits a (remainderP a k m d) ∧
    spreadScale s*d ∈ Icc (together c-e) (together c+e) ∧
    d ∈ Icc (rootLo (spreadScale s) N (contrast c+e))
      (rootHi (spreadScale s) N (contrast c+e)) := by
  simp only [startD,endD,mem_Icc,Admits,remainderP,max_le_iff,le_min_iff,
    div_le_iff₀' (scale_positive s),le_div_iff₀' (scale_positive s)]
  constructor
  · rintro ⟨⟨hl,h₁,h₃⟩,hu,h₂,h₄⟩
    exact ⟨⟨by linarith only [hl],by linarith only [hu]⟩,⟨h₁,h₂⟩,h₃,h₄⟩
  rintro ⟨⟨hl,hu⟩,⟨h₁,h₂⟩,h₃,h₄⟩
  exact ⟨⟨by linarith only [hl],h₁,h₃⟩,by linarith only [hu],h₂,h₄⟩

theorem split_window :
    (∃ r : Bool, d ∈ Icc (fromD s N k m c e r) (toD s N k m c e r)) ↔
    d ∈ Icc (startD s N k m c e) (endD s N k m c e) ∧
    0 ≤ curve (spreadScale s) 1 (targetD s k m c e) (d-fixedExcess a k m) := by
  rw [curve_above (scale_positive s)]
  simp only [Bool.exists_bool,fromD,toD,mem_Icc,if_true,Bool.false_eq_true,if_false,
    max_le_iff,le_min_iff]
  constructor
  · rintro (⟨hl,hu,hm⟩|⟨⟨hl,hm⟩,hu⟩)
    · exact ⟨⟨hl,hu⟩,Or.inl (by linarith only [hm])⟩
    exact ⟨⟨hl,hu⟩,Or.inr (by linarith only [hm])⟩
  rintro ⟨⟨hl,hu⟩,hm|hm⟩
  · exact Or.inl ⟨hl,hu,by linarith only [hm]⟩
  exact Or.inr ⟨⟨hl,by linarith only [hm]⟩,hu⟩

theorem branch_windows :
    branchOK s N k m c e d ↔
    N=k+m+1 ∧ 0 ≤ disc (spreadScale s) N (contrast c+e) ∧
      ∃ r : Bool, d ∈ Icc (fromD s N k m c e r) (toD s N k m c e r) := by
  rw [split_window,front_window,targetD]
  constructor
  · rintro ⟨h,h₁,h₂,h₃⟩
    obtain ⟨hv,hw⟩ := (curve_below (scale_positive s) _ _ _).mp ((low_parabola s h).mp h₂)
    exact ⟨h.1,hv,⟨h.2,h₁,hw⟩,(high_parabola s h).mp h₃⟩
  rintro ⟨hn,hv,⟨hr,h₁,hw⟩,h₃⟩
  have h : admissibleRow a N k m d := ⟨hn,hr⟩
  exact ⟨h,h₁,(low_parabola s h).mpr ((curve_below (scale_positive s) _ _ _).mpr ⟨hv,hw⟩),
    (high_parabola s h).mpr h₃⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.front_window
#print axioms Kasumi.Interaction.split_window
#print axioms Kasumi.Interaction.branch_windows
