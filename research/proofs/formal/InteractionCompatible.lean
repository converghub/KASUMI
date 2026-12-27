import InteractionRectangle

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

variable (s : Instant a) {N : ℕ} {v w c : Channels} {b : ℝ}

def supported (N : ℕ) (c : Channels) (b : ℝ) : Set Channels :=
  imagePairs s N ∩ {u | gap₁ c u ≤ b}

theorem compact_support (N : ℕ) (c : Channels) (b : ℝ) :
    IsCompact (supported s N c b) := by
  have h : Continuous (fun x => gap₁ c x) := by unfold gap₁; fun_prop
  exact (compact_image s N).inter_right (isClosed_le h continuous_const)

theorem clamp_axes {l h y : ℝ} (he : l ≤ h) :
    clampScalar l h y ∈ Icc l h ∧ |y-clampScalar l h y| ≤ |y-l| ∧
      |y-clampScalar l h y| ≤ |y-h| := by
  refine ⟨⟨le_min he (le_max_left ..),min_le_left ..⟩,?_,?_⟩
  · rw [scalar_distance le_rfl he y]
    exact le_add_of_nonneg_right (abs_nonneg _)
  rw [scalar_distance he le_rfl y]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem supported_axes (hv : v ∈ supported s N c b) (hw : w ∈ supported s N c b)
    (h₁ : v.1 ≤ w.1) (h₂ : w.2 ≤ v.2) :
    (∃ y, (v.1,y) ∈ supported s N c b ∧ (w.1,y) ∈ supported s N c b) ∧
    (∃ x, (x,v.2) ∈ supported s N c b ∧ (x,w.2) ∈ supported s N c b) := by
  obtain ⟨hx,hx₁,hx₂⟩ := clamp_axes (y:=c.1) h₁
  obtain ⟨hy,hy₁,hy₂⟩ := clamp_axes (y:=c.2) h₂
  constructor
  · refine ⟨clampScalar w.2 v.2 c.2,⟨crossing_rectangle s hv.1 hw.1 ⟨le_rfl,h₁⟩ hy,?_⟩,
      ⟨crossing_rectangle s hv.1 hw.1 ⟨h₁,le_rfl⟩ hy,?_⟩⟩
    · exact (add_le_add le_rfl hy₂).trans hv.2
    exact (add_le_add le_rfl hy₁).trans hw.2
  refine ⟨clampScalar v.1 w.1 c.1,⟨crossing_rectangle s hv.1 hw.1 hx ⟨h₂,le_rfl⟩,?_⟩,
    ⟨crossing_rectangle s hv.1 hw.1 hx ⟨le_rfl,h₂⟩,?_⟩⟩
  · exact (add_le_add hx₁ le_rfl).trans hv.2
  exact (add_le_add hx₂ le_rfl).trans hw.2

end Kasumi.Interaction
#print axioms Kasumi.Interaction.compact_support
#print axioms Kasumi.Interaction.clamp_axes
#print axioms Kasumi.Interaction.supported_axes
