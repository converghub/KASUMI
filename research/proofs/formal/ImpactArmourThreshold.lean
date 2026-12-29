import ImpactArmourThermal
import ImpactFiberObstruction

/-! A sharp variational threshold at a prescribed state. We maximize
minus the bare curvature divided by the penalty only where the bare
curvature is nonpositive. The kernel theorem excludes every zero
denominator on this closed set. An actual rank-one mode realizes the
threshold, which in general need not be given by the axial plane test. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Armour
open Coupled PhaseAffine CrystalStability

theorem plane_form (w k K J G p q : ℝ) :
    form w k K J G bendAxis (planeNormal p q) =
      k * (2*G*p*q + 2*w*J^2*(p^2 + q^2)) := by
  simp only [form,bare,penalty,plane_metric,plane_tangent,plane_jac_rate]
  simp [contract,dot,bendAxis,planeNormal,Fin.sum_univ_three]
  ring

theorem plane_bound {w k K J G : ℝ} (hk : 0 < k)
    (hn : ∀ a b : Vec, 0 ≤ form w k K J G a b) : |G| ≤ 2*w*J^2 := by
  have ha := hn bendAxis (planeNormal 1 1)
  have hb := hn bendAxis (planeNormal 1 (-1))
  rw [plane_form] at ha hb
  exact abs_le.mpr ⟨by linarith only [nonneg_of_mul_nonneg_right ha hk],
    by linarith only [nonneg_of_mul_nonneg_right hb hk]⟩

theorem threshold {k K J : ℝ} (hk : 0 < k) (hK : 0 < K) (hJ : 0 < J) (G : ℝ) :
    ∃ r : ℝ, |G| / (2*J^2) ≤ r ∧
      (∀ a b : Vec, 0 ≤ form r k K J G a b) ∧
      (∃ a ∈ directions, ∃ b ∈ directions, 0 < penalty k J G a b ∧ form r k K J G a b = 0) ∧
      (∀ w : ℝ, (∃ m : ℝ, 0 < m ∧ Coercive w m k K J G) ↔ r < w) := by
  let D := directions ×ˢ directions
  let A (p : Vec × Vec) := bare k K J G p.1 p.2
  let B (p : Vec × Vec) := penalty k J G p.1 p.2
  have hc : IsCompact D := directions_compact.prod directions_compact
  have hd : Continuous A ∧ Continuous B :=
    forms_continuous continuous_const continuous_const continuous_const continuous_const
      continuous_fst continuous_snd
  let S := D ∩ {p | A p ≤ 0}
  have hs : IsCompact S := hc.inter_right (isClosed_le hd.1 continuous_const)
  have hne : S.Nonempty := by
    refine ⟨(bendAxis,planeNormal 1 0),⟨?_,?_⟩,?_⟩
    · simp [directions,dot,bendAxis,Fin.sum_univ_three]
    · simp [directions,dot,planeNormal,Fin.sum_univ_three]
    change bare k K J G bendAxis (planeNormal 1 0) ≤ 0
    rw [bare,plane_metric,plane_jac_rate]
    simp [planeNormal]
  have hp (p : Vec × Vec) (h : p ∈ S) : 0 < B p := by
    apply lt_of_le_of_ne (penalty_nonneg hk.le _ _ _ _)
    intro he
    exact (not_lt_of_ge h.2) (kernel_positive hk hK hJ
      (direction_ne h.1.1) (direction_ne h.1.2) he.symm)
  obtain ⟨p,hp',hm⟩ := hs.exists_isMaxOn hne
    (hd.1.neg.continuousOn.div hd.2.continuousOn (fun x hx => (hp x hx).ne'))
  let r := -A p / B p
  have hr : 0 ≤ r := div_nonneg (neg_nonneg.mpr hp'.2) (hp p hp').le
  have he : form r k K J G p.1 p.2 = 0 := by
    change A p + (-A p / B p) * B p = 0
    rw [div_mul_cancel₀ _ (hp p hp').ne',add_neg_cancel]
  have hn (a b : Vec) : 0 ≤ form r k K J G a b := by
    suffices h : Coercive r 0 k K J G by simpa only [zero_mul] using h a b
    apply extend_bound
    intro u hu v hv
    rcases le_total 0 (bare k K J G u v) with h | h
    · exact add_nonneg h (mul_nonneg hr (penalty_nonneg hk.le _ _ _ _))
    have huv : (u,v) ∈ S := ⟨⟨hu,hv⟩,h⟩
    have hq : -A (u,v) / B (u,v) ≤ r := hm huv
    exact neg_le_iff_add_nonneg'.mp ((div_le_iff₀ (hp _ huv)).mp hq)
  refine ⟨r,(div_le_iff₀ (by positivity : 0 < 2*J^2)).mpr ?_,hn,
    ⟨p.1,hp'.1.1,p.2,hp'.1.2,hp p hp',he⟩,fun w => ?_⟩
  · linarith only [plane_bound hk hn]
  constructor
  · rintro ⟨m,hpos,h⟩
    apply lt_of_not_ge
    intro hw
    have hq := (h p.1 p.2).trans (form_mono hw hk.le le_rfl p.1 p.2)
    rw [he,show dot p.1 p.1 = 1 from hp'.1.1,show dot p.2 p.2 = 1 from hp'.1.2,
      one_mul,mul_one] at hq
    exact (not_lt_of_ge hq) hpos
  intro hw
  have hpos (q : Vec × Vec) (h : q ∈ D) : 0 < A q + w * B q := by
    rcases (penalty_nonneg hk.le J G q.1 q.2).eq_or_lt with hq | hq
    · have hz : B q = 0 := hq.symm
      rw [hz,mul_zero,add_zero]
      exact kernel_positive hk hK hJ (direction_ne h.1) (direction_ne h.2) hz
    exact (hn q.1 q.2).trans_lt (add_lt_add_left (mul_lt_mul_of_pos_right hw hq) _)
  obtain ⟨m,hpos',hl⟩ := hc.exists_forall_le'
    (hd.1.add (continuous_const.mul hd.2)).continuousOn hpos
  exact ⟨m,hpos',extend_bound fun a ha b hb => hl (a,b) ⟨ha,hb⟩⟩

end Kasumi.Impact.Atlas.Rail.Armour
#print axioms Kasumi.Impact.Atlas.Rail.Armour.plane_form
#print axioms Kasumi.Impact.Atlas.Rail.Armour.plane_bound
#print axioms Kasumi.Impact.Atlas.Rail.Armour.threshold
