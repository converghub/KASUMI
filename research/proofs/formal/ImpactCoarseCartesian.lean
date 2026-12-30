import ImpactCoarseSaturation

/-! Full energy on rectangular meshes. Even when density jumps in
the normal direction, the affine transverse profile contributes
exactly one twenty-fourth times cell mass times squared velocity range. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge MeasureTheory Finset

variable {l r x H Y K c : ℝ} {μ : Measure Vec} {D : Front} {f : Frame}

theorem common_center {a b u v z : ℝ} (hu : a*(u-z) = 0) (hv : b*(v-z) = 0) :
    pooled a b u v = 0 := by
  rcases mul_eq_zero.mp hu with ha|ha
  · simp [pooled,ha]
  rcases mul_eq_zero.mp hv with hb|hb
  · simp [pooled,hb]
  simp [pooled,sub_eq_zero.mp ha,sub_eq_zero.mp hb]

theorem box_left (B : Base) (hr : r ≤ x) (hc : Cut f (box B l r) 0 D (Plane x)) :
    ∀ᵐ p ∂box B l r, f.ρ p = D.a := by
  filter_upwards [hc.states,ae_mono (box_sub B) (slab_ae l r)] with p hs hp
  exact (hs.1 (hp.2.1.trans hr)).1

theorem box_right (B : Base) (hl : x ≤ l) (hc : Cut f (box B l r) 0 D (Plane x)) :
    ∀ᵐ p ∂box B l r, f.ρ p = D.b := by
  filter_upwards [hc.states,ae_mono (box_sub B) (slab_ae l r)] with p hs hp
  exact (hs.2 (not_le.mpr (hl.trans_lt hp.1))).1

theorem exact_shear (B : Base) (hl : l ≤ r)
    (h : LayerCell f (box B l r) D x (fun p => K*p 1+c)) :
    variance f (box B l r) 2 = massCell f (box B l r) * (K*height B)^2 / 24 := by
  rcases le_or_gt r x with hr|hr
  · exact (shear_cell B hl h.moments (box_left B hr h.cut) h.transverse).2.2
  rcases le_or_gt x l with ha|ha
  · exact (shear_cell B hl h.moments (box_right B ha h.cut) h.transverse).2.2
  rw [box_join B ha.le hr.le] at h ⊢
  have hp := layer_mono h (Measure.le_add_right le_rfl)
  have hq := layer_mono h (Measure.le_add_left le_rfl)
  obtain ⟨_,u,h₁⟩ := shear_cell B ha.le hp.moments (box_left B le_rfl hp.cut) hp.transverse
  obtain ⟨_,v,h₂⟩ := shear_cell B hr.le hq.moments (box_right B le_rfl hq.cut) hq.transverse
  rw [pair_variance h.moments,pair_mass h.moments,h₁,h₂,common_center u v]
  ring

theorem box_hidden (B : Base) (hl : l ≤ r)
    (h : LayerCell f (box B l r) D x (fun p => K*p 1+c)) :
    hidden f (box B l r) =
      variance f (box B l r) 0 + massCell f (box B l r) * (K*height B)^2 / 24 := by
  rw [hidden,Fin.sum_univ_three,one_velocity h.moments 1 0 h.middle,add_zero,exact_shear B hl h]

def Cartesian (H Y : ℝ) (μ : Measure Vec) : Prop :=
  ∃ (B : Base) (a b : ℝ), a ≤ b ∧ b-a ≤ H ∧ height B ≤ Y ∧ μ = box B a b

def UniformRows (H Y : ℝ) (μ : Measure Vec) : Prop :=
  ∃ (B : Base) (a b : ℝ), a ≤ b ∧ b-a ≤ H ∧ height B = Y ∧ μ = box B a b

theorem row_box (hu : UniformRows H Y μ) : Cartesian H Y μ := by
  obtain ⟨B,a,b,ha,hb,he,hm⟩ := hu
  exact ⟨B,a,b,ha,hb,he.le,hm⟩

theorem cartesian_slice (x : ℝ) (hb : Cartesian H Y μ) : SliceTest x H μ := by
  obtain ⟨B,a,b,_,hw,_,rfl⟩ := hb
  exact box_test B hw x

theorem cartesian_extent (hb : Cartesian H Y μ) : Width 0 H μ := by
  obtain ⟨B,a,b,_,hw,_,rfl⟩ := hb
  exact ⟨a,b,hw,ae_mono (box_sub B) ((slab_ae a b).mono fun _ h => ⟨h.1.le,h.2.1⟩)⟩

variable {C : Type*} [Fintype C] {m : C → Measure Vec}

theorem cartesian_bound (h : LayerCell f (slab l r) D x (fun p => K*p 1+c))
    (hp : slab l r = ∑ j, m j) (hh : 0 ≤ H) (hw : ∀ j, Cartesian H Y (m j)) :
    (∑ j, hidden f (m j)) ≤ peak D * H + massCell f (slab l r) * (K*Y)^2 / 24 := by
  have ha := slice_bound h.moments h.cut hp hh (fun j => cartesian_slice x (hw j))
  refine le_trans ?_ (add_le_add_right ha _)
  rw [(partition_conserved h.moments hp).1,sum_mul,sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hj := layer_mono h (piece_le hp j)
  obtain ⟨B,a,b,hab,_,hy,he⟩ := hw j
  rw [he] at hj ⊢
  rw [box_hidden B hab hj,mul_pow,mul_pow]
  have hb : 0 ≤ height B := sub_nonneg.mpr B.tall
  exact add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hy _) (sq_nonneg _))
    (mass_nonneg hj.moments)) (by norm_num)) _

theorem uniform_cost (h : LayerCell f (slab l r) D x (fun p => K*p 1+c))
    (hp : slab l r = ∑ j, m j) (hw : ∀ j, UniformRows H Y (m j)) :
    (∑ j, hidden f (m j)) =
      (∑ j, variance f (m j) 0) + massCell f (slab l r) * (K*Y)^2 / 24 := by
  rw [(partition_conserved h.moments hp).1,sum_mul,sum_div,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have hj := layer_mono h (piece_le hp j)
  obtain ⟨B,a,b,hab,_,hy,he⟩ := hw j
  rw [he] at hj ⊢
  rw [box_hidden B hab hj,hy]

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.common_center
#print axioms Kasumi.Impact.Coarse.box_left
#print axioms Kasumi.Impact.Coarse.box_right
#print axioms Kasumi.Impact.Coarse.exact_shear
#print axioms Kasumi.Impact.Coarse.box_hidden
#print axioms Kasumi.Impact.Coarse.row_box
#print axioms Kasumi.Impact.Coarse.cartesian_slice
#print axioms Kasumi.Impact.Coarse.cartesian_extent
#print axioms Kasumi.Impact.Coarse.cartesian_bound
#print axioms Kasumi.Impact.Coarse.uniform_cost
