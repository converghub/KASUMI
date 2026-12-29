import ImpactCoarseSharp

/-! A measurement keeps the transverse kinetic moments. It collapses
only the axial momentum inside one band, with arbitrary registration
of the front. The two endpoint registrations may be unrelated. -/
noncomputable section
namespace Kasumi.Impact.Hybrid
open Coarse Set

def loss (D : Coarse.Front) (H f : ℝ) := 4 * jumpCost D (H*f) (H*(1-f))
def cap (D : Coarse.Front) (H : ℝ) := 4 * (peak D * H)

variable (D : Coarse.Front) {H f : ℝ}

theorem part {f : ℝ} (hh : 0 ≤ H) (hf : f ∈ Icc (0:ℝ) 1) :
    0 ≤ H*f ∧ 0 ≤ H*(1-f) ∧ H*f + H*(1-f) = H :=
  ⟨mul_nonneg hh hf.1,mul_nonneg hh (sub_nonneg.mpr hf.2),by ring⟩

theorem loss_bounds (hh : 0 ≤ H) (hf : f ∈ Icc (0:ℝ) 1) :
    loss D H f ∈ Icc 0 (cap D H) := by
  obtain ⟨ha,hb,he⟩ := part hh hf
  have h := jump_bound D ha hb
  rw [he] at h
  exact ⟨mul_nonneg (by norm_num) (jump_nonneg D ha hb),mul_le_mul_of_nonneg_left h (by norm_num)⟩

theorem loss_zero (H : ℝ) : loss D H 0 = 0 := by simp [loss,jumpCost]

theorem continuous_loss (hh : 0 < H) : ContinuousOn (loss D H) (Icc 0 1) := by
  have hc : ∀ x ∈ Icc (0:ℝ) 1, cutMass D (H*x) (H*(1-x)) ≠ 0 := by
    intro x hx
    obtain ⟨hl,hr,he⟩ := part hh.le hx
    exact (cutMass_pos D hl hr (hh.trans_eq he.symm)).ne'
  unfold loss jumpCost
  exact continuousOn_const.mul (((((continuousOn_const.mul
    (continuousOn_const.mul continuousOn_id)).mul
    (continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id)))).div
    (by unfold cutMass; fun_prop) hc).mul continuousOn_const).div_const _)

theorem worst (hh : 0 < H) :
    ∃ t ∈ Icc (0:ℝ) 1, loss D H t = cap D H := by
  obtain ⟨hl,hr,he,_⟩ := optimal_split D H hh
  refine ⟨leftOpt D H/H,⟨(div_pos hl hh).le,(div_le_one hh).mpr (by linarith)⟩,?_⟩
  have eq : H * (leftOpt D H/H) = leftOpt D H := mul_div_cancel₀ _ hh.ne'
  unfold loss cap
  rw [eq,mul_sub,mul_one,eq,show H-leftOpt D H = rightOpt D H by linarith, peak_attained D hh]

theorem loss_range (hh : 0 ≤ H) : loss D H '' Icc 0 1 = Icc 0 (cap D H) := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ hf => loss_bounds D hh hf) ?_
  rcases hh.eq_or_lt with rfl|hp
  · simp [loss,jumpCost,cap]
  obtain ⟨t,ht,he⟩ := worst D hp
  have hsub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have hi := intermediate_value_Icc ht.1 ((continuous_loss D hp).mono hsub)
  rw [loss_zero,he] at hi
  exact hi.trans (image_mono hsub)

end Kasumi.Impact.Hybrid
#print axioms Kasumi.Impact.Hybrid.part
#print axioms Kasumi.Impact.Hybrid.loss_bounds
#print axioms Kasumi.Impact.Hybrid.loss_zero
#print axioms Kasumi.Impact.Hybrid.continuous_loss
#print axioms Kasumi.Impact.Hybrid.worst
#print axioms Kasumi.Impact.Hybrid.loss_range
