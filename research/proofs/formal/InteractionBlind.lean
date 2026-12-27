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


/-! Unknown total exposure. The reciprocal of the instrumental gain lies
in a known positive interval. The pair error is in raw instrument units. -/
structure Blind where
  low : ℝ
  high : ℝ
  c : Channels
  e : ℝ
  pos : 0 < low
  ordered : low ≤ high
  first : 0 ≤ c.1
  second : 0 ≤ c.2
  noise : 0 ≤ e
  live : 0 < together c+e

variable (G : Blind)
def minD := (together G.c-G.e)*G.low
def maxD := (together G.c+G.e)*G.high
def minFactor (d : ℝ) := max G.low (d/(together G.c+G.e))
def maxFactor (d : ℝ) :=
  if 0 < together G.c-G.e then min G.high (d/(together G.c-G.e)) else G.high
def limits (d : ℝ) := Icc (minFactor G d) (maxFactor G d)
def rescale (u : ℝ) (v : Channels) : Channels := (u*v.1,u*v.2)
def compatibleGain (v : Channels) :=
  ∃ u ∈ Icc G.low G.high, gap₁ (rescale u G.c) v ≤ u*G.e

variable {u d : ℝ}

theorem factor_compatible (hd : 0 ≤ d) :
    u ∈ limits G d ↔ u ∈ Icc G.low G.high ∧
      d ∈ Icc ((together G.c-G.e)*u) ((together G.c+G.e)*u) := by
  simp only [limits,minFactor,maxFactor,mem_Icc,max_le_iff,div_le_iff₀' G.live]
  split_ifs with h
  · simp only [le_min_iff,le_div_iff₀' h]
    tauto
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨⟨h₁,h₃⟩,(mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (G.pos.le.trans h₁)).trans hd,h₂⟩
  rintro ⟨⟨h₁,h₂⟩,_,h₃⟩
  exact ⟨⟨h₁,h₃⟩,h₂⟩

theorem factor_span (hd : 0 ≤ d) :
    minFactor G d ≤ maxFactor G d ↔ d ∈ Icc (minD G) (maxD G) := by
  simp only [minFactor,maxFactor,minD,maxD,mem_Icc,max_le_iff]
  split_ifs with h
  · have hx : d/(together G.c+G.e) ≤ d/(together G.c-G.e) :=
      div_le_div_of_nonneg_left hd h (by linarith only [G.noise])
    rw [le_min_iff,le_min_iff,and_iff_right G.ordered,and_iff_left hx,le_div_iff₀' h,
      div_le_iff₀' G.live]
  rw [and_iff_right G.ordered,div_le_iff₀' G.live,and_iff_right
    ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) G.pos.le).trans hd)]

theorem first_factor (d : ℝ) : 0 < minFactor G d := G.pos.trans_le (le_max_left ..)

theorem gain_fit {v : Channels} (hd : 0 ≤ together v) :
    compatibleGain G v ↔
      ∃ u ∈ limits G (together v), contrast v ∈
        Icc ((contrast G.c-G.e)*u) ((contrast G.c+G.e)*u) := by
  unfold compatibleGain
  apply exists_congr
  intro u
  rw [factor_compatible G hd,inside_diamond,and_assoc]
  have h₁ : together (rescale u G.c) = u*together G.c := by unfold together rescale; ring
  have h₂ : contrast (rescale u G.c) = u*contrast G.c := by unfold contrast rescale; ring
  rw [h₁,h₂,←mul_sub,←mul_add,←mul_sub,←mul_add,mul_comm u,mul_comm u,mul_comm u,mul_comm u]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.factor_compatible
#print axioms Kasumi.Interaction.factor_span
#print axioms Kasumi.Interaction.first_factor
#print axioms Kasumi.Interaction.gain_fit
