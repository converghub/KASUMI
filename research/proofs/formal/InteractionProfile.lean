import InteractionGap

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

/-! A nonnegative response field on any measure space. Integrability and
    positive mass preclude accidental use of a default integral. -/
structure Response (Ω : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  scale : Ω → ℝ
  nonneg : ∀ x, 0 ≤ scale x
  finite : Integrable scale μ
  positive : 0 < ∫ x, scale x ∂μ

variable (A : Response Ω)

def mass := ∫ x, A.scale x ∂A.μ
def profile (v : Channels) (x : Ω) : Channels := A.scale x • v
def combine (f : Ω → Channels) : Channels :=
  (∫ x, (f x).1 ∂A.μ,∫ x, (f x).2 ∂A.μ)
def finiteData (f : Ω → Channels) :=
  Integrable (fun x => (f x).1) A.μ ∧ Integrable (fun x => (f x).2) A.μ

def fits (ε : ℝ) (v : Channels) (f : Ω → Channels) :=
  finiteData A f ∧ (∫ x, gap₁ (f x) (profile A v x) ∂A.μ) ≤ ε

theorem positive_mass : 0 < mass A := A.positive

theorem finite_profile (v : Channels) : finiteData A (profile A v) :=
  ⟨A.finite.mul_const v.1,A.finite.mul_const v.2⟩

theorem combine_profile (v : Channels) : combine A (profile A v) = mass A • v := by
  ext <;> simp only [combine,profile,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,integral_mul_const,mass]

theorem cost_profile (u v : Channels) :
    (∫ x, gap₁ (profile A v x) (profile A u x) ∂A.μ) = mass A * gap₁ v u := by
  simp only [profile,gap_scale (A.nonneg _),integral_mul_const,mass]

theorem cost_finite {f g : Ω → Channels} (hf : finiteData A f) (hg : finiteData A g) :
    Integrable (fun x => gap₁ (f x) (g x)) A.μ :=
  (hf.1.sub hg.1).abs.add (hf.2.sub hg.2).abs

theorem cost_bound {f g : Ω → Channels} (hf : finiteData A f) (hg : finiteData A g) :
    gap₁ (combine A f) (combine A g) ≤ ∫ x, gap₁ (f x) (g x) ∂A.μ := by
  rw [combine,combine,gap₁]
  dsimp only
  rw [←integral_sub hf.1 hg.1,←integral_sub hf.2 hg.2]
  simp only [gap₁]
  apply le_trans _ (integral_add (hf.1.sub hg.1).abs (hf.2.sub hg.2).abs).symm.le
  exact add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs

theorem compressed_fit {f : Ω → Channels} (h : fits A ε u f) :
    gap₁ (combine A f) (mass A • u) ≤ ε := by
  rw [←combine_profile]
  exact (cost_bound A h.1 (finite_profile A u)).trans h.2

theorem reproduce_fit (h : gap₁ v u ≤ ε / mass A) :
    fits A ε u (profile A v) := by
  refine ⟨finite_profile A v,?_⟩
  rw [cost_profile,mul_comm]
  exact (le_div_iff₀ (positive_mass A)).mp h

end Kasumi.Interaction
#print axioms Kasumi.Interaction.positive_mass
#print axioms Kasumi.Interaction.finite_profile
#print axioms Kasumi.Interaction.combine_profile
#print axioms Kasumi.Interaction.cost_profile
#print axioms Kasumi.Interaction.cost_finite
#print axioms Kasumi.Interaction.cost_bound
#print axioms Kasumi.Interaction.compressed_fit
#print axioms Kasumi.Interaction.reproduce_fit
