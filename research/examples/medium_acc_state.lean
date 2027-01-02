import medium_wave

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

def ratio (M : ℝ) := 3*M^2/(M^2+2)

def tailP (M : ℝ) := (4*M^2-1)/6

def tailK (M : ℝ) := 2*tailP M/(ratio M)^2

def slip (M : ℝ) := M/ratio M

def gasState (t R V K Y : ℝ) : Wave.Gas :=
  if h : 0 < t ∧ 0 < R ∧ 0 < K then
    ⟨t^2*R,t^4*K*R^2/2,![t*V,Y,0],by obtain ⟨_,_,_⟩ := h; positivity,
      by obtain ⟨_,_,_⟩ := h; positivity⟩
  else Reaction.upstream 0 0 0

def LayerAt (K : ℝ) (R V : ℝ → ℝ) (x : ℝ) : Prop :=
  0 < R x ∧ ∃ r v : ℝ, HasDerivAt R r x ∧ HasDerivAt V v x ∧
    (V x-2*x)*r + R x*v = -2*R x ∧ (V x-2*x)*v + K*r = -V x

def stream (K : ℝ) (R V : ℝ → ℝ) (F : Wave.Profile) : Wave.Field :=
  fun t x _ z =>
    let ξ := x/t^2
    gasState t (R ξ) (V ξ) K (F (t^4*R ξ*(V ξ-2*ξ), z))

theorem ratio_gt {M : ℝ} (hM : 1 < M) : 1 < ratio M := by
  unfold ratio
  exact (lt_div_iff₀ (by positivity)).mpr (by nlinarith)

theorem tailK_pos {M : ℝ} (hM : 1 < M) : 0 < tailK M := by
  have := one_pos.trans (ratio_gt hM)
  have : 0 < tailP M := by unfold tailP; nlinarith
  unfold tailK
  positivity

theorem slip_pos {M : ℝ} (hM : 1 < M) : 0 < slip M :=
  div_pos (one_pos.trans hM) (one_pos.trans (ratio_gt hM))

theorem subsonic {M : ℝ} (hM : 1 < M) : slip M ^ 2 < tailK M * ratio M := by
  have hr := one_pos.trans (ratio_gt hM)
  have h : M^2 < 2*tailP M*ratio M := by
    unfold ratio tailP
    have hm := one_pos.trans hM
    field_simp
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith [mul_pos (sq_pos_of_pos hm) (show 0 < M^2-1 by nlinarith)]
  unfold slip tailK
  field_simp
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr h

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.ratio_gt
#print axioms Kasumi.FreeBoundary.Medium.Driven.tailK_pos
#print axioms Kasumi.FreeBoundary.Medium.Driven.slip_pos
#print axioms Kasumi.FreeBoundary.Medium.Driven.subsonic
