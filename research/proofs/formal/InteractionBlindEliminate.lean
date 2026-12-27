import InteractionBlindPlanes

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


variable (G : Blind) {u d z c : ℝ}
def chosenFactor (c d : ℝ) := if 0 ≤ c then minFactor G d else maxFactor G d

theorem chosen_mem (h : minFactor G d ≤ maxFactor G d) (c : ℝ) :
    chosenFactor G c d ∈ limits G d := by
  rw [chosenFactor,limits]
  split_ifs
  · exact left_mem_Icc.mpr h
  exact right_mem_Icc.mpr h

theorem chosen_le (h : u ∈ limits G d) (c : ℝ) : c*chosenFactor G c d ≤ c*u := by
  rw [chosenFactor]
  split_ifs with hc
  · exact mul_le_mul_of_nonneg_left h.1 hc
  exact mul_le_mul_of_nonpos_left h.2 (le_of_not_ge hc)

theorem fit_planes (hd : 0 ≤ d) (hz : -d ≤ z) (hz' : z ≤ d) :
    (∃ u ∈ limits G d, z ∈ Icc ((contrast G.c-G.e)*u) ((contrast G.c+G.e)*u)) ↔
      d ∈ Icc (minD G) (maxD G) ∧ cut G (firstCut G) d ≤ z ∧ cut G (lastCut G) d ≤ -z := by
  rw [lower_cut G hd hz,lower_cut G hd (neg_le_neg hz'),←factor_span G hd]
  change _ ↔ _ ∧ firstCut G*chosenFactor G (firstCut G) d ≤ z ∧
    lastCut G*chosenFactor G (lastCut G) d ≤ -z
  constructor
  · rintro ⟨u,hu,h₁,h₂⟩
    refine ⟨hu.1.trans hu.2,(chosen_le G hu _).trans h₁,(chosen_le G hu _).trans ?_⟩
    rw [lastCut,neg_mul]
    exact neg_le_neg h₂
  rintro ⟨hu,h₁,h₂⟩
  have hh : (contrast G.c-G.e) ≤ (contrast G.c+G.e) := by linarith only [G.noise]
  exact crossing_scale (first_factor G _).le (chosen_mem G hu (firstCut G))
    (chosen_mem G hu (lastCut G)) hh h₁ (by
      exact le_of_neg_le_neg (by rw [←neg_mul];exact h₂))

theorem gain_elimination {v : Channels} (hx : 0 ≤ v.1) (hy : 0 ≤ v.2) :
    compatibleGain G v ↔ spanCompatible G v := by
  rw [gain_fit G (add_nonneg hx hy)]
  exact fit_planes G (d:=together v) (z:=contrast v) (add_nonneg hx hy)
    (by unfold together contrast;linarith only [hx])
    (by unfold together contrast;linarith only [hy])

end Kasumi.Interaction
#print axioms Kasumi.Interaction.chosen_mem
#print axioms Kasumi.Interaction.chosen_le
#print axioms Kasumi.Interaction.fit_planes
#print axioms Kasumi.Interaction.gain_elimination
