import InteractionBlind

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


variable (G : Blind)
def cutBase (c : ℝ) := if 0 ≤ c then c*G.low else c*G.high
def cutSlope (c : ℝ) :=
  max (-1) (if 0 ≤ c then c/(together G.c+G.e)
    else if 0 < together G.c-G.e then c/(together G.c-G.e) else -1)
def cut (c d : ℝ) := max (cutBase G c) (cutSlope G c*d)
def firstCut := contrast G.c-G.e
def lastCut := -(contrast G.c+G.e)
def spanCompatible (v : Channels) :=
  together v ∈ Icc (minD G) (maxD G) ∧
  cut G (firstCut G) (together v) ≤ contrast v ∧
  cut G (lastCut G) (together v) ≤ -contrast v

variable {c d z : ℝ}
theorem slope_unit (hc : c ≤ together G.c+G.e) : cutSlope G c ∈ Icc (-1:ℝ) 1 := by
  refine ⟨le_max_left ..,max_le (by norm_num) ?_⟩
  split_ifs with h h'
  · rwa [div_le_one G.live]
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) h'.le).trans zero_le_one
  norm_num

theorem ends_unit :
    cutSlope G (firstCut G) ∈ Icc (-1:ℝ) 1 ∧ cutSlope G (lastCut G) ∈ Icc (-1:ℝ) 1 := by
  constructor <;> apply slope_unit <;> simp only [firstCut,lastCut,together,contrast] <;>
    linarith only [G.noise,G.first,G.second]

theorem lower_cut (hd : 0 ≤ d) (hz : -d ≤ z) :
    cut G c d ≤ z ↔ c*(if 0 ≤ c then minFactor G d else maxFactor G d) ≤ z := by
  simp only [cut,cutBase,cutSlope,minFactor,maxFactor,max_le_iff,
    max_mul_of_nonneg _ _ hd,neg_one_mul,and_iff_right hz]
  split_ifs with h h'
  · rw [mul_max_of_nonneg _ _ h,max_le_iff,div_mul_eq_mul_div,mul_div_assoc]
  · have hf (x y : ℝ) : c*min x y = max (c*x) (c*y) := by
      rcases le_total x y with e|e
      · rw [min_eq_left e,max_eq_left (mul_le_mul_of_nonpos_left e (le_of_not_ge h))]
      rw [min_eq_right e,max_eq_right (mul_le_mul_of_nonpos_left e (le_of_not_ge h))]
    rw [hf,max_le_iff,div_mul_eq_mul_div,mul_div_assoc]
  simp [hz]

theorem crossing_scale {l r u w A B z : ℝ}
    (hl : 0 ≤ l) (hu : u ∈ Icc l r) (hw : w ∈ Icc l r) (h : A ≤ B)
    (h₁ : A*u ≤ z) (h₂ : z ≤ B*w) :
    ∃ v ∈ Icc l r, z ∈ Icc (A*v) (B*v) := by
  by_cases e : z ≤ B*u
  · exact ⟨u,hu,h₁,e⟩
  have hn : B ≠ 0 := by rintro rfl; simp only [zero_mul] at e h₂; exact e h₂
  have hv : z/B ∈ Icc l r := by
    rcases lt_or_gt_of_ne hn with hB|hB
    · exact ⟨hw.1.trans ((le_div_iff_of_neg hB).mpr (by rwa [mul_comm B] at h₂)),
        ((div_le_iff_of_neg hB).mpr (by rw [mul_comm]; exact (lt_of_not_ge e).le)).trans hu.2⟩
    exact ⟨hu.1.trans ((le_div_iff₀ hB).mpr (by rw [mul_comm]; exact (lt_of_not_ge e).le)),
        ((div_le_iff₀ hB).mpr (by rwa [mul_comm B] at h₂)).trans hw.2⟩
  have he := mul_div_cancel₀ z hn
  exact ⟨_,hv,(mul_le_mul_of_nonneg_right h (hl.trans hv.1)).trans he.le,he.ge⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.slope_unit
#print axioms Kasumi.Interaction.ends_unit
#print axioms Kasumi.Interaction.lower_cut
#print axioms Kasumi.Interaction.crossing_scale
