import medium_acc_bulk
import medium_acc_jump
import medium_acc_inlet
import medium_acc_tail

/-! Evaluate both actual layer fields at the accelerating front and the
downstream field at the material interface. Moving currents use the
instantaneous speed, distinct from the front location divided by time. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Reaction Wave Set

structure Joined (M c b : ℝ) (Q U R V : ℝ → ℝ) (F : Profile) (t : ℝ) : Prop where
  left : ∀ x y z, x/t^2 ∈ Icc c (front M) → Bulk 1 Q U F t x y z
  right : ∀ x y z, x/t^2 ∈ Icc (front M) b → Bulk (tailK M) R V F t x y z
  traces : ∀ y z,
    stream 1 Q U F t (front M*t^2) y z = preShock M (front M) t (F (t^4*M,z)) ∧
    stream (tailK M) R V F t (front M*t^2) y z = postShock M (front M) t (F (t^4*M,z))
  face : ∀ z, Jump M (front M) t (F (t^4*M,z))
  curl : ∀ y z, vorticityZ (stream (tailK M) R V F) t (front M*t^2) y z =
    ratio M * vorticityZ (stream 1 Q U F) t (front M*t^2) y z
  fluxes : ∀ y z k, k ≠ .entropy →
    movingFlux k (2*front M*t) (stream (tailK M) R V F t (front M*t^2) y z) =
    movingFlux k (2*front M*t) (stream 1 Q U F t (front M*t^2) y z)
  entropy : ∀ y z,
    movingFlux .entropy (2*front M*t) (stream 1 Q U F t (front M*t^2) y z) <
    movingFlux .entropy (2*front M*t) (stream (tailK M) R V F t (front M*t^2) y z)
  wall : ∀ y z,
    let g := stream (tailK M) R V F t (b*t^2) y z
    g.v 0 = 2*b*t ∧ FrontHeat.p pistonGas g = (tailK M*(R b)^2/2)*t^4 ∧ g.v 1 = F (0,z)
  wallCurrent : ∀ y z k,
    let P := (tailK M*(R b)^2/2)*t^4
    movingFlux k (2*b*t) (stream (tailK M) R V F t (b*t^2) y z) =
      match k with
      | .momentum i => P*normal i
      | .energy => P*(2*b*t)
      | _ => 0

theorem material_current {g : Gas} {D P : ℝ} (hu : g.v 0 = D)
    (hp : FrontHeat.p pistonGas g = P) (k : Law) :
    movingFlux k D g =
      match k with
      | .momentum i => P*normal i
      | .energy => P*D
      | _ => 0 := by
  simp only [movingFlux,flux,hu,add_sub_cancel_left]
  cases k with
  | momentum i => fin_cases i <;> simp [pressureTerm,normal,hp]
  | energy => rw [pressureTerm,hp,hu]
  | _ => rfl

theorem matched_flux {L R : Gas} {D : ℝ} (h : FrontHeat.RH pistonGas normal D L R)
    (k : Law) (hk : k ≠ .entropy) : movingFlux k D R = movingFlux k D L := by
  have he := current_jump k (L := fun _ _ _ _ => L) (R := fun _ _ _ _ => R)
    (D := D) 0 0 0 h
  cases k <;> first | exact (hk rfl).elim | exact sub_eq_zero.mp he

theorem joined {M c b : ℝ} {Q U R V : ℝ → ℝ} {F : Profile} {t : ℝ}
    (hM : 1 < M) (hl : Inlet M (front M) c Q U) (hr : Resolved M b R V)
    (hF : ContDiff ℝ 1 F) (ht : 0 < t) : Joined M c b Q U R V F t := by
  have hs := pow_ne_zero 2 ht.ne'
  have hp := one_pos.trans (ratio_gt hM)
  have hg : t^4*ratio M*slip M = t^4*M := by
    rw [slip,mul_assoc,mul_div_cancel₀ _ hp.ne']
  have he (y z : ℝ) :
      stream 1 Q U F t (front M*t^2) y z = preShock M (front M) t (F (t^4*M,z)) ∧
      stream (tailK M) R V F t (front M*t^2) y z = postShock M (front M) t (F (t^4*M,z)) := by
    simp only [stream,preShock,postShock,mul_div_cancel_right₀ _ hs,hl.density,
      hl.velocity,hr.density,hr.velocity,add_sub_cancel_right,hg,mul_one,and_self]
  have hj (z : ℝ) := jump hM ht (front M) (F (t^4*M,z))
  have hL (x y z : ℝ) (hx : x/t^2 ∈ Icc c (front M)) :=
    bulk (x := x) one_pos hF ht (hl.bulk _ hx) y z
  have hR (x y z : ℝ) (hx : x/t^2 ∈ Icc (front M) b) :=
    bulk (x := x) (tailK_pos hM) hF ht (hr.eqs _ hx) y z
  have surface (y z : ℝ) :
      let g := stream (tailK M) R V F t (b*t^2) y z
      g.v 0 = 2*b*t ∧ FrontHeat.p pistonGas g = (tailK M*(R b)^2/2)*t^4 ∧ g.v 1 = F (0,z) := by
    have h : 0 < t ∧ 0 < R b ∧ 0 < tailK M :=
      ⟨ht,(hr.eqs _ (right_mem_Icc.mpr hr.width.le)).1,tailK_pos hM⟩
    simp only [stream,mul_div_cancel_right₀ _ hs,hr.wall,sub_self,mul_zero,gasState,
      dif_pos h,FrontHeat.p,pistonGas,sub_zero]
    exact ⟨mul_comm _ _,by ring,rfl⟩
  refine ⟨hL,hR,he,hj,?_,?_,?_,surface,fun y z k =>
    material_current (surface y z).1 (surface y z).2.1 k⟩
  · intro y z
    have ha := mul_div_cancel_right₀ (front M) hs
    rw [(hR _ y z (ha.symm ▸ left_mem_Icc.mpr hr.width.le)).curl,
      (hL _ y z (ha.symm ▸ right_mem_Icc.mpr hl.start.le)).curl]
    rw [ha,hl.density,hl.velocity,hr.density,hr.velocity,add_sub_cancel_right,
      add_sub_cancel_right,hg,mul_one,mul_one]
    ring
  · intro y z k hk
    rw [(he y z).1,(he y z).2]
    exact matched_flux (hj z).admissible.1 k hk
  · intro y z
    rw [(he y z).1,(he y z).2]
    apply sub_pos.mp
    have h := (hj z).entropy_pos
    simp only [movingFlux,flux,amount,pressureTerm,FrontHeat.entropyFlux,NormalTrace.j,
      normal_flux] at h ⊢
    linarith only [h]

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.material_current
#print axioms Kasumi.FreeBoundary.Medium.Driven.matched_flux
#print axioms Kasumi.FreeBoundary.Medium.Driven.joined
