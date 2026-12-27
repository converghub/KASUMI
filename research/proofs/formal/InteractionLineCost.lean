import InteractionChannels
import InteractionPositive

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
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (k : Index T)
    (r t : ℝ) (u : Cross) (ha : P.α ≠ 0) (ht : t ∈ times a)

def sectionPair (l b : ℝ) (f : ℝ → Channels) :=
  (∫ x in l..b, (f x).1, ∫ x in l..b, (f x).2)

def finiteSection (l b : ℝ) (f : ℝ → Channels) :=
  IntervalIntegrable (fun x => (f x).1) volume l b ∧
  IntervalIntegrable (fun x => (f x).2) volume l b

theorem true_finite (ha : P.α ≠ 0) (ht : t ∈ times a) :
    finiteSection (ξ+P.D*t) (finish T ξ+P.D*t) (fun x => detector P T ξ ((t,x),u)) :=
  ⟨(sensor_section P T ξ t u ha ht Prod.fst rfl).finite,
    (sensor_section P T ξ t u ha ht Prod.snd rfl).finite⟩

open intervalIntegral
theorem section_gap {l b : ℝ} (h : l ≤ b) {f g : ℝ → Channels} {E : ℝ → ℝ}
    (hf : finiteSection l b f) (hg : finiteSection l b g) (he : IntervalIntegrable E volume l b)
    (h₀ : ∀ᵐ x ∂volume.restrict (Icc l b), gap₁ (f x) (g x) ≤ E x) :
    gap₁ (sectionPair l b f) (sectionPair l b g) ≤ ∫ x in l..b, E x := by
  rw [sectionPair,sectionPair,gap₁]
  dsimp only
  rw [←integral_sub hf.1 hg.1,←integral_sub hf.2 hg.2]
  have h₁ := (hf.1.sub hg.1).abs
  have h₂ := (hf.2.sub hg.2).abs
  apply (add_le_add (abs_integral_le_integral_abs h) (abs_integral_le_integral_abs h)).trans
  rw [←integral_add h₁ h₂]
  exact integral_mono_ae_restrict h (h₁.add h₂) he h₀

end Kasumi.Interaction
#print axioms Kasumi.Interaction.true_finite
#print axioms Kasumi.Interaction.section_gap
