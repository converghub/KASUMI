import InteractionProfile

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

variable (A : Response Ω)

def reducePair (v : Channels) := (mass A)⁻¹ • v
def possible (ε η : ℝ) (u v : Channels) :=
  ∃ f : Ω → Channels, fits A ε u f ∧ gap₁ v (combine A f) ≤ η

theorem recover_pair (v : Channels) : reducePair A (mass A • v)=v :=
  inv_smul_smul₀ (positive_mass A).ne' v

theorem undo_pair (v : Channels) : mass A • reducePair A v=v :=
  smul_inv_smul₀ (positive_mass A).ne' v

theorem scale_distance :
    gap₁ (reducePair A v) u = gap₁ v (mass A • u) / mass A := by
  rw [eq_div_iff (positive_mass A).ne',mul_comm,←gap_scale (positive_mass A).le,undo_pair]

theorem profile_range :
    (∃ f, fits A ε u f ∧ combine A f=v) ↔ gap₁ v (mass A • u) ≤ ε := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact compressed_fit A hf
  intro h
  have hh : gap₁ (reducePair A v) u ≤ ε/mass A := by
    rw [scale_distance]
    exact div_le_div_of_nonneg_right h (positive_mass A).le
  exact ⟨profile A (reducePair A v),reproduce_fit A hh,
    (combine_profile A _).trans (undo_pair A v)⟩

theorem possible_iff (he : 0 ≤ ε) (hh : 0 ≤ η) :
    possible A ε η u v ↔ gap₁ v (mass A • u) ≤ ε+η := by
  rw [←gap_split he hh]
  constructor
  · rintro ⟨f,hf,hv⟩
    exact ⟨combine A f,compressed_fit A hf,hv⟩
  rintro ⟨w,h₁,h₂⟩
  obtain ⟨f,hf,rfl⟩ := (profile_range A).mpr h₁
  exact ⟨f,hf,h₂⟩

theorem normalized_iff (he : 0 ≤ ε) (hh : 0 ≤ η) :
    possible A ε η u v ↔ gap₁ (reducePair A v) u ≤ (ε+η)/mass A := by
  rw [possible_iff A he hh,scale_distance,div_le_div_iff_of_pos_right (positive_mass A)]

theorem full_iff (he : 0 ≤ ε) (hh : 0 ≤ η) (E : Channels → Prop) :
    (∀ v, possible A ε η u v → E (reducePair A v)) ↔
    (∀ w, gap₁ w u ≤ (ε+η)/mass A → E w) := by
  constructor
  · intro h w hw
    have ht : possible A ε η u (mass A • w) := by
      rw [normalized_iff A he hh,recover_pair]
      exact hw
    exact (recover_pair A w) ▸ h _ ht
  intro h v hv
  exact h _ ((normalized_iff A he hh).mp hv)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.recover_pair
#print axioms Kasumi.Interaction.undo_pair
#print axioms Kasumi.Interaction.scale_distance
#print axioms Kasumi.Interaction.profile_range
#print axioms Kasumi.Interaction.possible_iff
#print axioms Kasumi.Interaction.normalized_iff
#print axioms Kasumi.Interaction.full_iff
