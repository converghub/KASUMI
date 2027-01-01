import horizon_demo

noncomputable section
namespace Kasumi.FreeBoundary.Horizon
open Coupled hiding elastic
open Set MeasureTheory Filter Traction
open scoped Topology

variable {m : Motion} {v : Vec → Vec} {b : Body} {t c T a d : ℝ} {W : ℝ × Vec → Vec}

/-- Fields reported by the rational CAE command. The final quantifiers
cover all occupied labels in every pair of cells of the reported width,
independently of which evolution (even allowing acceleration) is used. -/
def Readout (c t n w d f ep ev : ℝ) (x u y : Vec) : Prop :=
  0 < n ∧ 0 < w ∧ w = 2/n ∧ dilation c t = d ∧ d^3 = f ∧
  x = ![0,w/2,w/2] ∧ x ∈ testBody.region ∧
  (Shear.reconstruct 0 w 0 w c).vel t x = u ∧
  (Shear.reconstruct 0 w 0 w c).pos t x = y ∧
  (∃ m, Evolution m testBody c t (Shear.v c)) ∧
  ∀ m, Evolution m testBody c t (Shear.v c) →
    (∀ᵐ z ∂testBody.vol, m.J t z = f) ∧
    ‖y - m.pos t x‖ = ep ∧ ‖u - m.vel t x‖ = ev ∧
    ∀ z ∈ testBody.region, ∀ a p : ℝ, z 1 ∈ Icc a (a+w) → z 2 ∈ Icc p (p+w) →
      let g := Shear.reconstruct a (a+w) p (p+w) c
      ‖g.pos t z - m.pos t z‖ ≤ ep ∧ ‖g.vel t z - m.vel t z‖ ≤ ev

theorem readout {n w f ep ev : ℝ} {x u y : Vec}
    (hn : 0 < n) (hw : 0 < w) (hwidth : w = 2/n) (ht : 0 ≤ t)
    (hd : dilation c t = d) (hp : 0 < d) (hf : d^3 = f)
    (he : w^2/4 = ev) (hb : t*ev = ep)
    (hx : x = ![0,w/2,w/2]) (hr : x ∈ testBody.region)
    (hu : (Shear.reconstruct 0 w 0 w c).vel t x = u)
    (hy : (Shear.reconstruct 0 w 0 w c).pos t x = y) :
    Readout c t n w d f ep ev x u y := by
  have hs := Shear.data submerged c
  have hk : testBody.region.Nonempty := ⟨x,hr⟩
  refine ⟨hn,hw,hwidth,hd,hf,hx,hr,hu,hy,
    ⟨_,launch hs (hd.symm ▸ hp)⟩,fun m hm => ?_⟩
  have ha := shear_admissible submerged hk ht hm
  have hi := right_mem_Icc.mpr ht
  have hj := (ha.exact hs hk t hi).gradient hs (hm.regular _ hi)
  have hq : Shear.radius 0 w 0 w = ev := by simp [Shear.radius,he]
  have hv : x 2 = (0+w)/2 := by rw [hx,zero_add]; rfl
  have hg := Shear.pointwise_sharp ha submerged hi hr hw le_rfl
    (show x 1 = (0+w)/2 by rw [hx,zero_add]; rfl) hw le_rfl hv
  rw [hu,hy,hq,hb] at hg
  refine ⟨?_,hg.1,hg.2,?_⟩
  · filter_upwards [hj] with z hz
    rw [hz.2,hd,hf]
  · intro z hz a p ha' hp'
    have bound := Shear.pointwise_bound ha submerged hi hz
      (by linarith : a < a+w) ha' (by linarith : p < p+w) hp'
    have heq : Shear.radius a (a+w) p (p+w) = ev := by
      simp only [Shear.radius,add_sub_cancel_left,max_self,he]
    rw [heq,hb] at bound
    exact bound

end Kasumi.FreeBoundary.Horizon
end
#print axioms Kasumi.FreeBoundary.Horizon.readout
