import InteractionBlindSupport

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


variable (G : Blind) (s : Instant a) {N : ℕ} {v w : Channels} {x y : ℝ}
theorem middle_corner (hv : v ∈ blindSet G s N) (hw : w ∈ blindSet G s N)
    (hx : x ∈ Icc v.1 w.1) (hy : y ∈ Icc w.2 v.2)
    (hd : x+y ∈ Icc (minD G) (maxD G)) :
    (x,y) ∈ blindSet G s N := by
  have hl := (ends_unit G).1
  have hu := (ends_unit G).2
  have hx₁ := sub_nonneg.mpr hx.1
  have hx₂ := sub_nonneg.mpr hx.2
  have hy₁ := sub_nonneg.mpr hy.1
  have hy₂ := sub_nonneg.mpr hy.2
  have h₁ := max_le_iff.mp hv.2.2.1
  have h₂ := max_le_iff.mp hw.2.2.2
  refine ⟨crossing_rectangle s hv.1 hw.1 hx hy,hd,?_,?_⟩
  · apply max_le
    · exact h₁.1.trans (sub_le_sub hx.1 hy.2)
    have he := h₁.2
    simp only [contrast,together] at he ⊢
    linarith only [he,mul_nonneg (sub_nonneg.mpr hl.2) hx₁,mul_nonneg (sub_nonneg.mpr hl.1) hy₂]
  apply max_le
  · exact h₂.1.trans (neg_le_neg (sub_le_sub hx.2 hy.1))
  have he := h₂.2
  simp only [contrast,together] at he ⊢
  linarith only [he,mul_nonneg (sub_nonneg.mpr hu.1) hx₂,mul_nonneg (sub_nonneg.mpr hu.2) hy₁]

theorem common_axis {i j l h x y : ℝ} (hi : i ≤ j) (hx : x ≤ y)
    (he : y-x ≤ h-l) (ha : l ≤ x+j) (hb : y+i ≤ h) :
    ∃ m ∈ Icc i j, x+m ∈ Icc l h ∧ y+m ∈ Icc l h := by
  let m := max i (l-x)
  have h₁ : i ≤ m := le_max_left ..
  have h₂ : l-x ≤ m := le_max_right ..
  have h₃ : m ≤ j := max_le hi (by linarith only [ha])
  have h₄ : m ≤ h-y := max_le (by linarith only [hb]) (by linarith only [he])
  exact ⟨m,⟨h₁,h₃⟩,⟨by linarith only [h₂],by linarith only [hx,h₄]⟩,
    by linarith only [hx,h₂],by linarith only [h₄]⟩

theorem blind_axes (hv : v ∈ blindSet G s N) (hw : w ∈ blindSet G s N)
    (h₁ : v.1 ≤ w.1) (h₂ : w.2 ≤ v.2) :
    (∃ y, (v.1,y) ∈ blindSet G s N ∧ (w.1,y) ∈ blindSet G s N) ∧
    (∃ x, (x,v.2) ∈ blindSet G s N ∧ (x,w.2) ∈ blindSet G s N) := by
  constructor
  · obtain ⟨y,hy,hl,hr⟩ := common_axis h₂ h₁
      (axis_limits G s hv hw).1 hv.2.1.1 hw.2.1.2
    exact ⟨_,middle_corner G s hv hw ⟨le_rfl,h₁⟩ hy hl,middle_corner G s hv hw ⟨h₁,le_rfl⟩ hy hr⟩
  obtain ⟨x,hx,hl,hr⟩ := common_axis h₁ h₂
    (axis_limits G s hw hv).2 (by rw [add_comm]; exact hw.2.1.1) (by rw [add_comm]; exact hv.2.1.2)
  rw [add_comm] at hl
  rw [add_comm] at hr
  exact ⟨_,middle_corner G s hv hw hx ⟨h₂,le_rfl⟩ hr,middle_corner G s hv hw hx ⟨le_rfl,h₂⟩ hl⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.middle_corner
#print axioms Kasumi.Interaction.common_axis
#print axioms Kasumi.Interaction.blind_axes
