import ImpactCoarseSharp

/-! Tangential motion need not be constant on either side. A Lipschitz
profile contributes quadratically in the corresponding coordinate width,
independently of the position and inclination of the cell boundary. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Finset

def Slope (f : Frame) (μ : Measure Vec) (k : Axis) (K : ℝ) :=
  0 ≤ K ∧ ∃ (a b : ℝ) (g : ℝ → ℝ),
    (∀ᵐ p ∂μ, p k ∈ Set.Icc a b ∧ f.v 2 p = g (p k)) ∧
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |g x-g y| ≤ K * |x-y|

variable {f : Frame} {μ ν : Measure Vec} {k : Axis} {K H X₀ : ℝ}
  {D : Front} {v : Vec → ℝ} {l x r : ℝ}

theorem slope_mono (h : Slope f μ k K) (e : ν ≤ μ) : Slope f ν k K := by
  obtain ⟨hk,a,b,g,hp,hg⟩ := h
  exact ⟨hk,a,b,g,ae_mono e hp,hg⟩

theorem slope_variance (h : Moments f μ) (hs : Slope f μ k K) (hw : Width k H μ) :
    variance f μ 2 ≤ massCell f μ * (K * H)^2 / 8 := by
  by_cases he : μ = 0
  · simp [he,variance,massCell]
  haveI := ae_neBot.mpr he
  obtain ⟨hk,a,b,g,hp,hg⟩ := hs
  obtain ⟨l,r,hw,hq⟩ := hw
  let c := (max l a + min r b)/2
  have hm : max l a ≤ min r b := by
    obtain ⟨p,hp,hq⟩ := (hp.and hq).exists
    exact (max_le hq.1 hp.1.1).trans (le_min hq.2 hp.1.2)
  have hc : c ∈ Set.Icc a b := by
    unfold c
    constructor <;> linarith only [hm,le_max_right l a,min_le_right r b]
  have hu : ∀ᵐ p ∂μ, |f.v 2 p - g c| ≤ K * (H/2) := by
    filter_upwards [hp,hq] with p hp hq
    rw [hp.2]
    apply (hg _ hp.1 _ hc).trans
    apply mul_le_mul_of_nonneg_left _ hk
    have hl := max_le hq.1 hp.1.1
    have hr := le_min hq.2 hp.1.2
    unfold c
    rw [abs_le]
    constructor <;> linarith only [hl,hr,hw,le_max_left l a,min_le_left r b]
  exact (oscillation_bound h 2 (g c) _ hu).trans_eq (by ring)

theorem shear_slope {c : ℝ} (h : LayerCell f (slab l r) D x (fun p => K * p 1 + c))
    (hk : 0 ≤ K) : Slope f (slab l r) 1 K := by
  refine ⟨hk,0,1,fun z => K*z+c,?_,fun u _ v _ => ?_⟩
  · filter_upwards [slab_ae l r,h.transverse] with p hp hv
    exact ⟨hp.2.2.1,hv⟩
  rw [add_sub_add_right_eq_sub,←mul_sub,abs_mul,abs_of_nonneg hk]

variable {C : Type*} [Fintype C] {m : C → Measure Vec}

theorem tangential_mesh (h : LayerCell f μ D x v) (hs : Slope f μ k K)
    (hm : μ = ∑ j, m j) (hw : ∀ j, Width k H (m j)) :
    (∑ j, hidden f (m j)) - (∑ j, variance f (m j) 0) ∈
      Set.Icc 0 (massCell f μ * (K*H)^2 / 8) := by
  have he (j : C) : hidden f (m j) - variance f (m j) 0 = variance f (m j) 2 := by
    have hj := layer_mono h (piece_le hm j)
    rw [hidden,Fin.sum_univ_three,one_velocity hj.moments 1 0 hj.middle]
    ring
  rw [←sum_sub_distrib]
  simp only [he]
  constructor
  · exact sum_nonneg fun j _ => variance_nonneg (moments_piece h.moments hm j) 2
  rw [(partition_conserved h.moments hm).1,sum_mul,sum_div]
  exact sum_le_sum fun j _ => slope_variance (moments_piece h.moments hm j)
    (slope_mono hs (piece_le hm j)) (hw j)

theorem layer_upper (h : LayerCell f (slab l r) D x v) (hs : Slope f (slab l r) k K)
    (hm : slab l r = ∑ j, m j) (hx : 0 ≤ X₀) (hd : ∀ j, Width 0 X₀ (m j))
    (hw : ∀ j, Width k H (m j)) :
    (∑ j, hidden f (m j)) ≤ jumpCost D X₀ X₀ + massCell f (slab l r) * (K*H)^2 / 8 := by
  have h₁ := oblique_bound h.moments h.cut hm hx hd
  have h₂ := (tangential_mesh h hs hm hw).2
  linarith only [h₁,h₂]

theorem aligned_upper (h : LayerCell f (slab l r) D x v) (hs : Slope f (slab l r) k K)
    (hm : slab l r = ∑ j, m j) {a b : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : ∀ j, InBand x a b (m j)) (hw : ∀ j, Width k H (m j)) :
    (∑ j, hidden f (m j)) ≤ peak D * (b-a) + massCell f (slab l r) * (K*H)^2 / 8 := by
  have h₁ := common_band_bound h.moments h.cut hm ha hb hc
  have h₂ := (tangential_mesh h hs hm hw).2
  linarith only [h₁,h₂]

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.slope_mono
#print axioms Kasumi.Impact.Coarse.slope_variance
#print axioms Kasumi.Impact.Coarse.shear_slope
#print axioms Kasumi.Impact.Coarse.tangential_mesh
#print axioms Kasumi.Impact.Coarse.layer_upper
#print axioms Kasumi.Impact.Coarse.aligned_upper
