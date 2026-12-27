import InteractionFiniteImage
import InteractionCompatible
import InteractionDiamond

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

def axisLow (N : ℕ) (c : Channels) (e d : ℝ) :=
  max (lowShare s N d) ((spreadScale s*d+contrast c-e)/2)
def axisHigh (k m : ℕ) (c : Channels) (e d : ℝ) :=
  min (highShare s k m d) ((spreadScale s*d+contrast c+e)/2)

def branchOK (N k m : ℕ) (c : Channels) (e d : ℝ) :=
  admissibleRow a N k m d ∧
  spreadScale s*d ∈ Icc (together c-e) (together c+e) ∧
  2*lowShare s N d-spreadScale s*d ≤ contrast c+e ∧
  contrast c-e ≤ 2*highShare s k m d-spreadScale s*d

theorem branch_interval (h : branchOK s N k m c e d) :
    axisLow s N c e d ≤ axisHigh s k m c e d := by
  obtain ⟨hr,⟨h₁,h₂⟩,h₃,h₄⟩ := h
  rw [axisLow,axisHigh,max_le_iff]
  exact ⟨le_min (lower_member s hr) (by linarith only [h₃]),
    le_min (by linarith only [h₄]) (by linarith only [h₁,h₂])⟩

theorem row_supported (hn : 0 < N) :
    rowPair s d z ∈ supported s N c e ↔
    ∃ k m, branchOK s N k m c e d ∧ z ∈ Icc (axisLow s N c e d) (axisHigh s k m c e d) := by
  rw [supported,mem_inter_iff,finite_image s hn (row_total s d z),mem_setOf_eq,
    inside_diamond,row_total]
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

theorem total_supported (hn : 0 < N) :
    (∃ v ∈ supported s N c e, together v=spreadScale s*d) ↔
      ∃ k m, branchOK s N k m c e d := by
  constructor
  · rintro ⟨v,hv,ht⟩
    rw [row_eq s ht rfl,row_supported s hn] at hv
    obtain ⟨k,m,hk,_⟩ := hv
    exact ⟨k,m,hk⟩
  rintro ⟨k,m,h⟩
  exact ⟨_,(row_supported s hn).mpr ⟨k,m,h,left_mem_Icc.mpr (branch_interval s h)⟩,row_total s _ _⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.branch_interval
#print axioms Kasumi.Interaction.row_supported
#print axioms Kasumi.Interaction.total_supported
