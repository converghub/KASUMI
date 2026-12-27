import InteractionBlindSupport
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

variable (G : Blind) (s : Instant a) {k m N : ℕ} {v : Channels} {d z : ℝ}

def measuredLow (N : ℕ) (d : ℝ) :=
  max (lowShare s N d) ((spreadScale s*d + cut G (firstCut G) (spreadScale s*d))/2)
def measuredHigh (k m : ℕ) (d : ℝ) :=
  min (highShare s k m d) ((spreadScale s*d - cut G (lastCut G) (spreadScale s*d))/2)
def blindBranch (N k m : ℕ) (d : ℝ) :=
  admissibleRow a N k m d ∧
    spreadScale s*d ∈ Icc (minD G) (maxD G) ∧
    2*lowShare s N d-spreadScale s*d ≤ -cut G (lastCut G) (spreadScale s*d) ∧
    cut G (firstCut G) (spreadScale s*d) ≤ 2*highShare s k m d-spreadScale s*d

theorem excess_positive (h : admissibleRow a N k m d) : 0 < d := by
  have hh := strong h.2
  unfold remainderP at hh
  have he : 0 ≤ fixedExcess a k m :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (a.strong.le.trans a.valid)))
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr a.strong.le))
  linarith only [hh,he]

theorem cuts_meet (hd : 0 ≤ d) (h : d ∈ Icc (minD G) (maxD G)) :
    cut G (firstCut G) d ≤ -cut G (lastCut G) d := by
  obtain ⟨u,hu⟩ := Set.nonempty_Icc.mpr ((factor_span G hd).mpr h)
  obtain ⟨h₁,h₂⟩ := (factor_compatible G hd).mp hu
  have hp := G.pos.le.trans h₁.1
  have hc : contrast G.c-G.e ≤ together G.c-G.e := by
    unfold contrast together;linarith only [G.second]
  have hz : together G.c-G.e ≥ -(contrast G.c+G.e) := by
    unfold contrast together;linarith only [G.first]
  let z := max (-d) ((contrast G.c-G.e)*u)
  have hl : -d ≤ z := le_max_left ..
  have hh : z ≤ d := max_le (neg_le_self hd) ((mul_le_mul_of_nonneg_right hc hp).trans h₂.1)
  have ht : z ≤ (contrast G.c+G.e)*u := by
    have he := (mul_le_mul_of_nonneg_right hz hp).trans h₂.1
    exact max_le (by linarith only [he]) (mul_le_mul_of_nonneg_right
      (by linarith only [G.noise]) hp)
  obtain ⟨_,hf,hg⟩ := (fit_planes G hd hl hh).mp ⟨u,hu,le_max_right ..,ht⟩
  linarith only [hf,hg]

theorem blind_interval (h : blindBranch G s N k m d) :
    measuredLow G s N d ≤ measuredHigh G s k m d := by
  obtain ⟨hr,h₁,h₂,h₃⟩ := h
  have h₄ := cuts_meet G (mul_pos (scale_positive s) (excess_positive hr)).le h₁
  rw [measuredLow,measuredHigh,max_le_iff]
  exact ⟨le_min (lower_member s hr) (by linarith only [h₂]),
    le_min (by linarith only [h₃]) (by linarith only [h₄])⟩

theorem blind_row (hn : 0 < N) :
    rowPair s d z ∈ blindSet G s N ↔
    ∃ k m, blindBranch G s N k m d ∧
      z ∈ Icc (measuredLow G s N d) (measuredHigh G s k m d) := by
  rw [blindSet,mem_inter_iff,finite_image s hn (row_total s d z),mem_setOf_eq,
    spanCompatible,row_total]
  have hq : contrast (rowPair s d z) = 2*z-spreadScale s*d := by
    simp only [contrast,rowPair]; ring
  rw [hq]
  constructor
  · rintro ⟨⟨i,j,h₁,h₂⟩,h₃,⟨h₄,h₅⟩⟩
    change z ∈ Icc _ _ at h₂
    refine ⟨i,j,⟨h₁,h₃,?_,?_⟩,max_le h₂.1 ?_,le_min h₂.2 ?_⟩ <;>
      linarith only [h₂.1,h₂.2,h₄,h₅]
  rintro ⟨i,j,⟨h₁,h₂,_⟩,⟨h₃,h₄⟩⟩
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp h₃
  obtain ⟨h₇,h₈⟩ := le_min_iff.mp h₄
  exact ⟨⟨i,j,h₁,h₅,h₇⟩,h₂,by constructor <;> linarith only [h₆,h₈]⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.excess_positive
#print axioms Kasumi.Interaction.cuts_meet
#print axioms Kasumi.Interaction.blind_interval
#print axioms Kasumi.Interaction.blind_row
