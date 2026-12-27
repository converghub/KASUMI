import InteractionContinuity
import FanSensors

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

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]
variable {u v : Channels} {δ ε η : ℝ}


theorem gap_scale {b : ℝ} (hb : 0 ≤ b) (u v : Channels) :
    gap₁ (b • u) (b • v) = b*gap₁ u v := by
  simp only [gap₁,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,←mul_sub,abs_mul,abs_of_nonneg hb,
    mul_add]

def between (u v : Channels) (b : ℝ) : Channels := u + b • (v-u)

theorem gap_left {b : ℝ} (hb : 0 ≤ b) :
    gap₁ (between u v b) u = b*gap₁ v u := by
  simp only [between,gap₁,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul,add_sub_cancel_left,abs_mul,abs_of_nonneg hb,mul_add]

theorem gap_right {b : ℝ} (hb : b ≤ 1) :
    gap₁ v (between u v b) = (1-b)*gap₁ v u := by
  have he (x y : ℝ) : x-(y+b*(x-y)) = (1-b)*(x-y) := by ring
  simp only [between,gap₁,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul,he,abs_mul,abs_of_nonneg (sub_nonneg.mpr hb),mul_add]

theorem gap_split (he : 0 ≤ ε) (hh : 0 ≤ η) :
    (∃ w, gap₁ w u ≤ ε ∧ gap₁ v w ≤ η) ↔ gap₁ v u ≤ ε+η := by
  constructor
  · rintro ⟨w,h₁,h₂⟩
    linarith only [gap_tri v w u,h₁,h₂]
  intro h
  rcases eq_or_lt_of_le (add_nonneg he hh) with h₀|h₀
  · exact ⟨u,by simp [gap₁,he],by linarith only [he,hh,h,h₀]⟩
  let b := ε/(ε+η)
  have hb : 0 ≤ b := div_nonneg he h₀.le
  have hu : b ≤ 1 := (div_le_one h₀).mpr (le_add_of_nonneg_right hh)
  have hl : b*(ε+η)=ε := div_mul_cancel₀ _ h₀.ne'
  refine ⟨between u v b,?_,?_⟩
  · rw [gap_left hb]
    exact (mul_le_mul_of_nonneg_left h hb).trans_eq hl
  rw [gap_right hu]
  apply (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)).trans
  rw [sub_mul,one_mul,hl,add_sub_cancel_left]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.gap_scale
#print axioms Kasumi.Interaction.gap_left
#print axioms Kasumi.Interaction.gap_right
#print axioms Kasumi.Interaction.gap_split
