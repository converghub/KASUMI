import medium_ann_gas_bulk

/-! The traces are taken in the local normal frame at each azimuth y.
The azimuthal vorticity is minus the displayed radial derivative. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Reaction Wave Set
open Driven (front tailK ratio slip preShock postShock jump Jump tailK_pos ratio_gt
  gasState material_current matched_flux)

structure Joined (M c b : ℝ) (Q U R V : ℝ → ℝ) (F : Profile) (t : ℝ) : Prop where
  left : ∀ x y z, x/t^2 ∈ Icc c (front M) → Bulk 1 Q U F t x y z
  right : ∀ x y z, x/t^2 ∈ Icc (front M) b → Bulk (tailK M) R V F t x y z
  traces : ∀ y z,
    tube 1 Q U F t (front M*t^2) y z = preShock M (front M) t (F (t^6*front M*M,y)) ∧
    tube (tailK M) R V F t (front M*t^2) y z = postShock M (front M) t (F (t^6*front M*M,y))
  face : ∀ y, Jump M (front M) t (F (t^6*front M*M,y))
  curl : ∀ y z, deriv (fun s => (tube (tailK M) R V F t s y z).v 1) (front M*t^2) =
    ratio M * deriv (fun s => (tube 1 Q U F t s y z).v 1) (front M*t^2)
  fluxes : ∀ y z k, k ≠ .entropy →
    movingFlux k (2*front M*t) (tube (tailK M) R V F t (front M*t^2) y z) =
    movingFlux k (2*front M*t) (tube 1 Q U F t (front M*t^2) y z)
  entropy : ∀ y z,
    movingFlux .entropy (2*front M*t) (tube 1 Q U F t (front M*t^2) y z) <
    movingFlux .entropy (2*front M*t) (tube (tailK M) R V F t (front M*t^2) y z)
  wall : ∀ y z,
    let g := tube (tailK M) R V F t (b*t^2) y z
    g.v 0 = 2*b*t ∧ FrontHeat.p pistonGas g = (tailK M*(R b)^2/2)*t^4 ∧ g.v 1 = F (0,y)
  wallCurrent : ∀ y z k,
    let P := (tailK M*(R b)^2/2)*t^4
    movingFlux k (2*b*t) (tube (tailK M) R V F t (b*t^2) y z) =
      match k with
      | .momentum i => P*normal i
      | .energy => P*(2*b*t)
      | _ => 0

theorem joined {M c b : ℝ} {Q U R V : ℝ → ℝ} {F : Profile} {t : ℝ}
    (hM : 1 < M) (hc : c ≤ front M) (he : front M ≤ b)
    (hl : ∀ r ∈ Icc c (front M), Layer 1 Q U r)
    (hQ : Q (front M) = 1) (hU : U (front M) = M+2*front M)
    (hr : ∀ r ∈ Icc (front M) b, Layer (tailK M) R V r)
    (hR : R (front M) = ratio M) (hV : V (front M) = slip M+2*front M)
    (hb : V b = 2*b)
    (hF : ContDiff ℝ 1 F) (ht : 0 < t) : Joined M c b Q U R V F t := by
  have hs := pow_ne_zero 2 ht.ne'
  have hp := one_pos.trans (ratio_gt hM)
  have hg : t^6*front M*ratio M*slip M = t^6*front M*M := by
    rw [slip,mul_assoc,mul_div_cancel₀ _ hp.ne']
  have hts (y z : ℝ) :
      tube 1 Q U F t (front M*t^2) y z = preShock M (front M) t (F (t^6*front M*M,y)) ∧
      tube (tailK M) R V F t (front M*t^2) y z = postShock M (front M) t (F (t^6*front M*M,y)) := by
    simp only [tube,preShock,postShock,mul_div_cancel_right₀ _ hs,hQ,
      hU,hR,hV,add_sub_cancel_right,hg,mul_one,and_self]
  have hj (y : ℝ) := jump hM ht (front M) (F (t^6*front M*M,y))
  have hL (x y z : ℝ) (hx : x/t^2 ∈ Icc c (front M)) :=
    bulk (r := x) one_pos hF ht (hl _ hx) y z
  have hRt (x y z : ℝ) (hx : x/t^2 ∈ Icc (front M) b) :=
    bulk (r := x) (tailK_pos hM) hF ht (hr _ hx) y z
  have surface (y z : ℝ) :
      let g := tube (tailK M) R V F t (b*t^2) y z
      g.v 0 = 2*b*t ∧ FrontHeat.p pistonGas g = (tailK M*(R b)^2/2)*t^4 ∧ g.v 1 = F (0,y) := by
    have h : 0 < t ∧ 0 < R b ∧ 0 < tailK M :=
      ⟨ht,(hr _ (right_mem_Icc.mpr he)).2.1,tailK_pos hM⟩
    simp only [tube,mul_div_cancel_right₀ _ hs,hb,sub_self,mul_zero,gasState,
      dif_pos h,FrontHeat.p,pistonGas,sub_zero]
    exact ⟨mul_comm _ _,by ring,rfl⟩
  refine ⟨hL,hRt,hts,hj,?_,?_,?_,surface,fun y z k =>
    material_current (surface y z).1 (surface y z).2.1 k⟩
  · intro y z
    have ha := mul_div_cancel_right₀ (front M) hs
    rw [(hRt _ y z (ha.symm ▸ left_mem_Icc.mpr he)).curl,
      (hL _ y z (ha.symm ▸ right_mem_Icc.mpr hc)).curl]
    simp only [ha,hQ,hU,hR,hV,add_sub_cancel_right,hg,mul_one]
    ring
  · intro y z k hk
    rw [(hts y z).1,(hts y z).2]
    exact matched_flux (hj y).admissible.1 k hk
  · intro y z
    rw [(hts y z).1,(hts y z).2]
    apply sub_pos.mp
    have h := (hj y).entropy_pos
    simp only [movingFlux,flux,amount,pressureTerm,FrontHeat.entropyFlux,NormalTrace.j,
      normal_flux] at h ⊢
    linarith only [h]

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.joined
