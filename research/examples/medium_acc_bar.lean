import medium_acc_bar_local

/-! Work through the liquid surface drives a preloaded bar with four
dissipative branches. The load is fixed in material coordinates. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Set Bar

def receiverEnergy (b L ρl ρs k t : ℝ) :=
  (∫ _ : ℝ in (0:ℝ)..L, ρl*(speed b t)^2/2) +
    ∫ y in (0:ℝ)..1, energy b L ρl ρs k t y

theorem receiver_integral (b L ρl ρs k t : ℝ) :
    receiverEnergy b L ρl ρs k t =
    k*(q b t)^3/3 + (ρl*L+ρs/3)*((speed b t)^2/2-2*b*q b t) := by
  let f := fun y : ℝ =>
    ρs*(speed b t)^2/2*(y-y^2+y^3/3) + (k*(q b t)^3/3-2*b*ρl*L*q b t)*y -
    2*b*ρs*q b t*(y^2/2-y^3/6)
  have hd (y : ℝ) (_ : y ∈ uIcc (0:ℝ) 1) :
      HasDerivAt f (energy b L ρl ρs k t y) y := by
    have h := hasDerivAt_id' y
    refine ((((h.sub (h.pow 2)).add ((h.pow 3).div_const 3)).const_mul
      (ρs*(speed b t)^2/2)).add (h.const_mul (k*(q b t)^3/3-2*b*ρl*L*q b t)) |>.sub
      ((((h.pow 2).div_const 2).sub ((h.pow 3).div_const 6)).const_mul (2*b*ρs*q b t))).congr_deriv ?_
    norm_num [energy,velocity,preload]
    ring
  have hc : Continuous (energy b L ρl ρs k t) := by
    unfold energy velocity preload
    fun_prop
  rw [receiverEnergy,intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  unfold f
  ring

theorem receiver_rate (b L ρl ρs k t : ℝ) :
    HasDerivAt (receiverEnergy b L ρl ρs k) (2*k*b^3*t^5) t := by
  have h : receiverEnergy b L ρl ρs k = fun s => k*(q b s)^3/3 := by
    funext s
    rw [receiver_integral,q,speed]
    ring
  rw [h]
  exact ((((q_rate b t).pow 3).const_mul k).div_const 3).congr_deriv
    (by norm_num [q,speed]; ring)

structure Receiver (b P L ρl ρs k : ℝ) (d : Fin 4 → ℝ) (t : ℝ) : Prop where
  parameters : 0 < b ∧ 0 < P ∧ 0 < L ∧ 0 < ρl ∧ 0 < ρs ∧ 0 < k ∧ 0 < t
  liquid : ∀ y ∈ Icc 0 L, LiquidAt b P ρl t y
  bar : ∀ y ∈ Icc 0 1, SolidAt b L ρl ρs k d t y
  positive : 0 < 1-q b t
  surface : water b t 0 = b*t^2 ∧ speed b t = 2*b*t ∧ pressure b P ρl t 0 = P*t^4
  contact : water b t L = solid b L t 0 ∧ speed b t = velocity b t 0 ∧
    Bar.stress b L ρl ρs k d t 0 = -pressure b P ρl t L
  anchor : solid b L t 1 = L+1 ∧ velocity b t 1 = 0
  dissipation : ∀ i, 0 < d i*(2*b*t)^5
  stored : HasDerivAt (receiverEnergy b L ρl ρs k) (2*k*b^3*t^5) t
  budget : 2*k*b^3*t^5 + (∑ i, d i*(2*b*t)^5) = P*t^4*(2*b*t)

/-- The traction defect scales with t⁴, even off the matched family. -/
theorem contact_residual (b P L ρl ρs k : ℝ) (d : Fin 4 → ℝ) (t : ℝ) :
    Bar.stress b L ρl ρs k d t 0 + pressure b P ρl t L =
      (P - (k*b^2 + ∑ i, d i*(2*b)^4))*t^4 := by
  unfold Bar.stress pressure preload q speed
  have h : (∑ i, d i*(2*b*t)^4) = (∑ i, d i*(2*b)^4)*t^4 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  ring

theorem contact_iff {b P L ρl ρs k : ℝ} {d : Fin 4 → ℝ} {t : ℝ} (ht : 0 < t) :
    Bar.stress b L ρl ρs k d t 0 = -pressure b P ρl t L ↔
      k*b^2 + (∑ i, d i*(2*b)^4) = P := by
  rw [← add_eq_zero_iff_eq_neg,contact_residual,mul_eq_zero]
  exact ⟨fun h => (sub_eq_zero.mp (h.resolve_right (pow_ne_zero 4 ht.ne'))).symm,
    fun h => Or.inl (sub_eq_zero.mpr h.symm)⟩

theorem receiver {b P L ρl ρs k : ℝ} {d : Fin 4 → ℝ} {t : ℝ}
    (hb : 0 < b) (hP : 0 < P) (hL : 0 < L) (hl : 0 < ρl) (hs : 0 < ρs)
    (hk : 0 < k) (hd : ∀ i, 0 < d i) (he : k*b^2 + (∑ i, d i*(2*b)^4) = P)
    (ht : 0 < t) (hp : 0 < P*t^4-2*b*ρl*L) (hq : b*t^2 < 1) :
    Receiver b P L ρl ρs k d t := by
  refine ⟨⟨hb,hP,hL,hl,hs,hk,ht⟩,fun y hy => liquid_at hb hl hp hy,
    fun y _ => solid_at b L ρl ρs k d t y,sub_pos.mpr hq,?_,?_,?_,?_,receiver_rate _ _ _ _ _ _,?_⟩
  · exact ⟨by simp [water,q],rfl,by simp [pressure]⟩
  · exact ⟨by simp [water,solid,add_comm],by simp [velocity],(contact_iff ht).mpr he⟩
  · simp [solid,velocity]
  · intro i
    have := hd i
    positivity
  · rw [← he,add_mul,add_mul,Finset.sum_mul,Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.receiver_integral
#print axioms Kasumi.FreeBoundary.Medium.Driven.receiver_rate
#print axioms Kasumi.FreeBoundary.Medium.Driven.contact_residual
#print axioms Kasumi.FreeBoundary.Medium.Driven.contact_iff
#print axioms Kasumi.FreeBoundary.Medium.Driven.receiver
