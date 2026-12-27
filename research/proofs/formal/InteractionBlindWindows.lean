import InteractionBlindGaps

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

variable (G : Blind) (s : Instant a) {k m N : ℕ} {v : Channels} {d z : ℝ}

def lowerD (N k m : ℕ) := max (fixedExcess a k m + a.lo - 1)
    (max (minD G/spreadScale s) (rootLo (spreadScale s) N (-cutBase G (lastCut G))))
def upperD (N k m : ℕ) := min (fixedExcess a k m + a.hi - 1)
    (min (maxD G/spreadScale s)
      (min (rootHi (spreadScale s) N (-cutBase G (lastCut G))) (capD G a N k m)))
def startBlind (N k m : ℕ) :=
  gapLeft (lowerD G s N k m) (firstRoot G s k m) (lastRoot G s k m)
    (angledLo G a k m) (angledHi G a k m)
def endBlind (N k m : ℕ) :=
  gapRight (upperD G s N k m) (firstRoot G s k m) (angledLo G a k m)

theorem front_blind :
    d ∈ Icc (lowerD G s N k m) (upperD G s N k m) ↔
    Admits a (remainderP a k m d) ∧
    spreadScale s*d ∈ Icc (minD G) (maxD G) ∧
    d ∈ Icc (rootLo (spreadScale s) N (-cutBase G (lastCut G)))
      (rootHi (spreadScale s) N (-cutBase G (lastCut G))) ∧ d ≤ capD G a N k m := by
  simp only [lowerD,upperD,mem_Icc,Admits,remainderP,max_le_iff,le_min_iff,
    div_le_iff₀' (scale_positive s),le_div_iff₀' (scale_positive s)]
  constructor
  · rintro ⟨⟨hl,h₁,h₃⟩,hu,h₂,h₄,h₅⟩
    exact ⟨⟨by linarith only [hl],by linarith only [hu]⟩,⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅⟩
  rintro ⟨⟨hl,hu⟩,⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅⟩
  exact ⟨⟨by linarith only [hl],h₁,h₃⟩,by linarith only [hu],h₂,h₄,h₅⟩

theorem blind_windows_iff (hc : 0 < G.c.2+G.e) :
    blindBranch G s N k m d ↔
    N=k+m+1 ∧ 0 ≤ disc (spreadScale s) N (-cutBase G (lastCut G)) ∧
      ∃ j : Fin 3, d ∈ Icc (startBlind G s N k m j) (endBlind G s N k m j) := by
  rw [startBlind,endBlind,gaps_iff,front_blind]
  constructor
  · rintro ⟨h,h₁,h₂,h₃⟩
    obtain ⟨heq,hr⟩ := (both_upper G s h).mp h₂
    exact ⟨h.1,heq,⟨h.2,h₁,hr⟩,(both_lower G s hc h).mp h₃⟩
  rintro ⟨hn,hd,⟨hr,h₁,h₂⟩,h₃⟩
  have h : admissibleRow a N k m d := ⟨hn,hr⟩
  exact ⟨h,h₁,(both_upper G s h).mpr ⟨hd,h₂⟩,(both_lower G s hc h).mpr h₃⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.front_blind
#print axioms Kasumi.Interaction.blind_windows_iff
