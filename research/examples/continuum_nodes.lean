import continuum_chamber

/-! Convert finite residual data with certified evaluation errors and a
modulus between nodes to a bound over the space-time box. -/
noncomputable section
namespace Kasumi.Continuum.Chamber
open Coupled General General.Thermal Exchange Evolve EvolveMotion Set Metric
open scoped NNReal

variable {F : Law} {u v g : Profile} {K : ℝ≥0} {R δ ε : ℝ}

/-- The three energy rows use the same samples. The remaining mechanical
rows and the net exchange row are checked by the chamber identities. -/
def defect (F : Law) (v : Profile) (z : X) := derivative v z - F z (v z)

structure Samples where
  points : Finset X
  measured : X → Vec
  fill : ℝ
  slope : ℝ≥0
  roundoff : ℝ
  ceiling : ℝ

def Samples.total (s : Samples) := s.ceiling + s.roundoff + s.slope * s.fill

structure Resolved (s : Samples) (F : Law) (v : Profile) : Prop where
  inside : ∀ z ∈ s.points, z ∈ box
  cover : ∀ x ∈ box, ∃ z ∈ s.points, dist x z ≤ s.fill
  regular : LipschitzOnWith s.slope (defect F v) box
  evaluation : ∀ z ∈ s.points, dist (defect F v z) (s.measured z) ≤ s.roundoff
  readings : ∀ z ∈ s.points, ‖s.measured z‖ ≤ s.ceiling

theorem all_rows {s : Samples} (h : Resolved s F v) (hc : ContDiff ℝ 1 v) :
    Within F v s.total := by
  apply (residual_iff F hc).mpr
  intro x hx
  obtain ⟨z,hz,hd⟩ := h.cover x hx
  have hd' := (h.regular.dist_le_mul x hx z (h.inside z hz)).trans
    (mul_le_mul_of_nonneg_left hd s.slope.coe_nonneg)
  rw [dist_eq_norm]
  change ‖defect F v x‖ ≤ _
  rw [← dist_zero_right]
  have hi := dist_triangle4 (defect F v x) (defect F v z) (s.measured z) 0
  rw [dist_zero_right (s.measured z)] at hi
  unfold Samples.total
  linarith only [hi,hd',h.evaluation z hz,h.readings z hz]

def RangeLip (F : Law) (K : ℝ≥0) (R : ℝ) :=
  ∀ z ∈ box, LipschitzOnWith K (F z) (closedBall 0 R)

def InRange (v : Profile) (R : ℝ) := ∀ x ∈ box, ‖v x‖ ≤ R

/-- A Lipschitz bound restricted to the certified energy range is enough. -/
theorem error_on_range (hu : ContDiff ℝ 1 u) (he : ExactRate F u)
    (hv : ContDiff ℝ 1 v) (hl : RangeLip F K R)
    (h₁ : InRange u R) (h₂ : InRange v R) (hr : Within F v ε)
    (h₀ : ∀ x ∈ box, x 0 = 0 → dist (u x) (v x) ≤ δ) {x : X} (hx : x ∈ box) :
    dist (u x) (v x) ≤ gronwallBound δ K ε (x 0) ∧
    dist (F x (u x)) (F x (v x)) ≤ K * gronwallBound δ K ε (x 0) := by
  have a := exact_track (exact_path hu he hx)
  have b := approximate_path hv hr hx
  have mem {w : Profile} (h : InRange w R) {z : X} (hz : z ∈ box) :
      w z ∈ closedBall (0:Vec) R := by simpa only [mem_closedBall,dist_zero_right] using h z hz
  have hs (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      LipschitzOnWith K (dynamics F x t) (closedBall 0 R) :=
    hl _ (line_box hx (Ico_subset_Icc_self ht))
  have hd := dist_le_of_approx_trajectories_ODE_of_mem (s := fun _ => closedBall (0:Vec) R)
    hs a.cont a.deriv a.residual (fun _ ht => mem h₁ (line_box hx (Ico_subset_Icc_self ht)))
    b.cont b.deriv b.residual (fun _ ht => mem h₂ (line_box hx (Ico_subset_Icc_self ht)))
    (h₀ _ (line_box hx (left_mem_Icc.mpr zero_le_one)) rfl) (x 0) ⟨hx.1,hx.2.1⟩
  simp only [line_self,zero_add,sub_zero] at hd
  exact ⟨hd,((hl x hx).dist_le_mul _ (mem h₁ hx) _ (mem h₂ hx)).trans
    (mul_le_mul_of_nonneg_left hd K.coe_nonneg)⟩

end Kasumi.Continuum.Chamber
end
#print axioms Kasumi.Continuum.Chamber.all_rows
#print axioms Kasumi.Continuum.Chamber.error_on_range
