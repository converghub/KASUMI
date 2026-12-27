import InteractionRisk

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

def together (x : Channels) := x.1+x.2
def clampScalar (l h y : ℝ) := min h (max l y)
def clampPair (l h y : Channels) : Channels :=
  (clampScalar l.1 h.1 y.1,clampScalar l.2 h.2 y.2)

variable {l h x y : Channels}

theorem together_le (he : x ≤ y) : together x ≤ together y := add_le_add he.1 he.2

theorem gap_order (he : x ≤ y) : gap₁ x y = together y-together x := by
  rw [gap₁,abs_of_nonpos (sub_nonpos.mpr he.1),abs_of_nonpos (sub_nonpos.mpr he.2),together,together]
  ring

theorem together_gap (x y : Channels) : |together x-together y| ≤ gap₁ x y := by
  rw [together,together,add_sub_add_comm]
  exact abs_add_le _ _

theorem inside_clamp (h₀ : l ≤ h) (y : Channels) : clampPair l h y ∈ Icc l h :=
  ⟨⟨le_min h₀.1 (le_max_left ..),le_min h₀.2 (le_max_left ..)⟩,
   ⟨min_le_left ..,min_le_left ..⟩⟩

theorem clamp_same (hx : x ∈ Icc l h) : clampPair l h x = x := by
  simp only [clampPair,clampScalar,max_eq_right hx.1.1,max_eq_right hx.1.2,
    min_eq_right hx.2.1,min_eq_right hx.2.2]

theorem scalar_distance {l h x : ℝ} (h₁ : l ≤ x) (h₂ : x ≤ h) (y : ℝ) :
    |y-x| = |y-clampScalar l h y|+|clampScalar l h y-x| := by
  rcases le_total y l with he|he
  · rw [clampScalar,max_eq_left he,min_eq_right (h₁.trans h₂),
      abs_of_nonpos (sub_nonpos.mpr (he.trans h₁)),abs_of_nonpos (sub_nonpos.mpr he),
      abs_of_nonpos (sub_nonpos.mpr h₁)]
    ring
  rw [clampScalar,max_eq_right he]
  rcases le_total y h with hv|hv
  · rw [min_eq_right hv,sub_self,abs_zero,zero_add]
  rw [min_eq_left hv,abs_of_nonneg (sub_nonneg.mpr (h₂.trans hv)),
    abs_of_nonneg (sub_nonneg.mpr hv),abs_of_nonneg (sub_nonneg.mpr h₂)]
  ring

theorem cost_clamp (hx : x ∈ Icc l h) (y : Channels) :
    gap₁ y x = gap₁ y (clampPair l h y) + gap₁ (clampPair l h y) x := by
  simp only [gap₁,clampPair]
  rw [scalar_distance hx.1.1 hx.2.1 y.1,scalar_distance hx.1.2 hx.2.2 y.2]
  ring

theorem fit_clamp (hx : x ∈ Icc l h) (y : Channels) (e : ℝ) :
    gap₁ y x ≤ e ↔ gap₁ (clampPair l h y) x ≤ e-gap₁ y (clampPair l h y) := by
  rw [cost_clamp hx,le_sub_iff_add_le',add_comm]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.together_le
#print axioms Kasumi.Interaction.gap_order
#print axioms Kasumi.Interaction.together_gap
#print axioms Kasumi.Interaction.inside_clamp
#print axioms Kasumi.Interaction.clamp_same
#print axioms Kasumi.Interaction.scalar_distance
#print axioms Kasumi.Interaction.cost_clamp
#print axioms Kasumi.Interaction.fit_clamp
