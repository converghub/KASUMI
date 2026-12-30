import ImpactBandSpace

/-! The full achievable set of the signed spatial error. The initial
and final strips are sampled independently in a single solution. -/
noncomputable section
namespace Kasumi.Impact.Hybrid
open Coarse Film Set

variable (d : Setup) {S : Stack} (w : Window S)
  (h : S.Oriented) {A B f g : ℝ}

def entryCap {S : Stack} (A : ℝ) := cap (compressionFront S.gas) A
def exitCap (B : ℝ) := cap (plateFront S h) B
def spatial (A B f g : ℝ) := finalLoss d w B g - initialLoss d w A f

theorem start_room : 0 ≤ initialSpace w :=
  le_min (sub_nonneg.mpr w.initial)
    (sub_nonneg.mpr (mul_neg_of_pos_of_neg S.gas.speed_pos w.early).le)

include h in
theorem end_room : 0 ≤ finalSpace w := by
  refine le_min (sub_nonneg.mpr ?_) (sub_nonneg.mpr w.final)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_of_lt h) (sub_nonneg.mpr w.late.le))

theorem refined {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    x / n ∈ Icc 0 x := by
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨div_nonneg hx (by positivity),div_le_self hx ht⟩

variable (ha : A ∈ Icc 0 (initialSpace w)) (hb : B ∈ Icc 0 (finalSpace w))

include h ha hb in
theorem aperture (hf : f ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1) :
    spatial d w A B f g ∈ Icc (-entryCap (S := S) A) (exitCap h B) := by
  rw [spatial,initial_loss d w h ha hf,final_loss d w h hb hg]
  obtain ⟨h₁,h₂⟩ := loss_bounds (compressionFront S.gas) ha.1 hf
  obtain ⟨h₃,h₄⟩ := loss_bounds (plateFront S h) hb.1 hg
  exact ⟨by unfold entryCap; linarith,by unfold exitCap; linarith⟩

include h ha hb in
theorem all_shifts :
    {s | ∃ f ∈ Icc (0:ℝ) 1, ∃ g ∈ Icc (0:ℝ) 1, spatial d w A B f g = s} =
      Icc (-entryCap (S := S) A) (exitCap h B) := by
  ext s
  constructor
  · rintro ⟨f,hf,g,hg,rfl⟩
    exact aperture d w h ha hb hf hg
  rintro ⟨hl,hr⟩
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  rcases le_total s 0 with hs|hs
  · have hm : -s ∈ loss (compressionFront S.gas) A '' Icc 0 1 := by
      rw [loss_range _ ha.1]
      exact ⟨neg_nonneg.mpr hs,neg_le.mp hl⟩
    obtain ⟨f,hf,he⟩ := hm
    exact ⟨f,hf,0,hz,by rw [spatial,initial_loss d w h ha hf,
      final_loss d w h hb hz,loss_zero,he,zero_sub,neg_neg]⟩
  have hm : s ∈ loss (plateFront S h) B '' Icc 0 1 := by
    rw [loss_range _ hb.1]
    exact ⟨hs,hr⟩
  obtain ⟨g,hg,he⟩ := hm
  exact ⟨0,hz,g,hg,by rw [spatial,initial_loss d w h ha hz,
    final_loss d w h hb hg,loss_zero,he,sub_zero]⟩

end Kasumi.Impact.Hybrid
#print axioms Kasumi.Impact.Hybrid.start_room
#print axioms Kasumi.Impact.Hybrid.end_room
#print axioms Kasumi.Impact.Hybrid.refined
#print axioms Kasumi.Impact.Hybrid.aperture
#print axioms Kasumi.Impact.Hybrid.all_shifts
