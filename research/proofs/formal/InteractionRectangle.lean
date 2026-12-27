import InteractionFixedSum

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

variable {N : ℕ} {v w u : Channels} (s : Instant a)
variable {f g : Fin N → ℝ}

theorem gap_order_converse (h : gap₁ w v = together w-together v) : v ≤ w := by
  unfold gap₁ together at h
  constructor
  · linarith only [h,neg_le_abs (w.1-v.1),le_abs_self (w.2-v.2)]
  linarith only [h,le_abs_self (w.1-v.1),neg_le_abs (w.2-v.2)]

theorem locate_total (hv : v ∈ imagePairs s N) {d : ℝ}
    (hd : d ∈ Icc (together (lowPair a N s)) (together (highPair a N s))) :
    ∃ w ∈ imagePairs s N, together w = d ∧ (w ≤ v ∨ v ≤ w) := by
  obtain ⟨T,rfl,rfl⟩ := (train_image s N).mp hv
  rcases le_total d (together (expected T s)) with he|he
  · obtain ⟨S,hS,hg,hs⟩ := attain_down T s (sub_nonneg.mpr he) (sub_le_sub le_rfl hd.1)
    refine ⟨expected S s,(train_image s _).mpr ⟨S,hS,rfl⟩,?_,Or.inl ?_⟩
    · rw [hs,sub_sub_cancel]
    exact gap_order_converse (by rw [hg,hs,sub_sub_cancel])
  obtain ⟨S,hS,hg,hs⟩ := attain_up T s (sub_nonneg.mpr he) (sub_le_sub hd.2 le_rfl)
  refine ⟨expected S s,(train_image s _).mpr ⟨S,hS,rfl⟩,?_,Or.inr ?_⟩
  · rw [hs,add_sub_cancel]
  exact gap_order_converse (by rw [gap_symm,hg,hs,add_sub_cancel_left])

/-- Oppositely ordered signals force every point of the intervening
rectangle to lie in the exact image. -/
theorem crossing_rectangle (hv : v ∈ imagePairs s N) (hw : w ∈ imagePairs s N)
    (h₁ : u.1 ∈ Icc v.1 w.1) (h₂ : u.2 ∈ Icc w.2 v.2) : u ∈ imagePairs s N := by
  have av := image_order s hv
  have aw := image_order s hw
  have hu : u ∈ Icc (lowPair a N s) (highPair a N s) :=
    ⟨⟨av.1.1.trans h₁.1,aw.1.2.trans h₂.1⟩,⟨h₁.2.trans aw.2.1,h₂.2.trans av.2.2⟩⟩
  have h : together u ∈ Icc (together (lowPair a N s)) (together (highPair a N s)) :=
    ⟨together_le hu.1,together_le hu.2⟩
  obtain ⟨l,hl,el,hvl⟩ := locate_total s hv h
  obtain ⟨b,hb,eb,hwb⟩ := locate_total s hw h
  apply vertical_fill s hl hb el eb
  unfold together at el eb
  constructor
  · rcases hvl with he|he
    · exact he.1.trans h₁.1
    linarith only [el,he.2,h₂.2]
  rcases hwb with he|he
  · linarith only [eb,he.2,h₂.1]
  exact h₁.2.trans he.1

end Kasumi.Interaction
#print axioms Kasumi.Interaction.gap_order_converse
#print axioms Kasumi.Interaction.locate_total
#print axioms Kasumi.Interaction.crossing_rectangle
