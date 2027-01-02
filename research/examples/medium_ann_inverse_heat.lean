import medium_ann_inverse_work

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus

/-! Thermal error, per unit angle and axial length. The independently
known contribution C can be the incident-shock heating rate. -/

def liquidCap (H q m u ε : ℝ) :=
  2 * ε * H * darcyWeight H q u * viscWeight H q u / tapDet H q m u

structure HeatBounds (H q m u v ε : ℝ) (p : Taps) (f : Dissipation) (α μ η β s : ℝ) :
    Prop where
  drag : |f.darcy * H^2 * (Real.log u - Real.log q) -
    α * H^2 * (Real.log u - Real.log q)| ≤ liquidCap H q m u ε
  liquid : |2*f.liquid*H^2*(1/q^2 - 1/u^2) - 2*μ*H^2*(1/q^2 - 1/u^2)| ≤ liquidCap H q m u ε
  solid : |2*f.solid*H^2*(1/u^2 - 1/v^2) - 2*η*H^2*(1/u^2 - 1/v^2)| ≤ 2*ε*H
  sleeve : |p.force * p.slip - β*s^2| ≤ ε * (|p.force| + |p.slip| + ε)
  radial : |recoveredWork H q u v f - recoveredWork H q u v ⟨α,μ,η,β⟩| ≤ 2*ε*H
  total : ∀ C : ℝ,
    |(C + recoveredWork H q u v f + p.force*p.slip) -
      (C + recoveredWork H q u v ⟨α,μ,η,β⟩ + β*s^2)| ≤
        2*ε*H + ε*(|p.force| + |p.slip| + ε)

theorem heat_bounds {H q m u v ε α μ η β s : ℝ} {p r : Taps} {f : Dissipation}
    (hH : 0 < H) (hq : 0 < q) (hm : q < m) (hu : m < u) (hv : u < v)
    (h : TapBounds H q m u v ε p r f ⟨α,μ,η,β⟩)
    (hf : r.force = β*s) (hs : r.slip = s)
    (hw : |recoveredWork H q u v f - recoveredWork H q u v ⟨α,μ,η,β⟩| ≤ 2*ε*H) :
    HeatBounds H q m u v ε p f α μ η β s := by
  obtain ⟨ha,hb,_⟩ := tap_band hH hq (hm.trans hu)
  have hc := (tap_band hH ((hq.trans hm).trans hu) hv).2.1
  have hsl := h.friction
  rw [hf,hs,mul_assoc,← pow_two] at hsl
  refine ⟨?_,?_,?_,hsl,hw,?_⟩
  · rw [show f.darcy * H^2 * (Real.log u - Real.log q) - α * H^2 * (Real.log u - Real.log q) =
      (f.darcy-α) * (H * darcyWeight H q u) by unfold darcyWeight; ring,
      abs_mul, abs_of_pos (mul_pos hH ha)]
    exact (mul_le_mul_of_nonneg_right h.darcy (mul_pos hH ha).le).trans_eq
      (by unfold liquidCap; ring)
  · rw [show 2*f.liquid*H^2*(1/q^2 - 1/u^2) - 2*μ*H^2*(1/q^2 - 1/u^2) =
      (f.liquid-μ) * (H * viscWeight H q u) by unfold viscWeight; ring,
      abs_mul, abs_of_pos (mul_pos hH hb)]
    exact (mul_le_mul_of_nonneg_right h.liquid (mul_pos hH hb).le).trans_eq
      (by unfold liquidCap; ring)
  · rw [show 2*f.solid*H^2*(1/u^2 - 1/v^2) - 2*η*H^2*(1/u^2 - 1/v^2) =
      (f.solid-η) * (H * viscWeight H u v) by unfold viscWeight; ring,
      abs_mul, abs_of_pos (mul_pos hH hc)]
    exact (mul_le_mul_of_nonneg_right h.solid (mul_pos hH hc).le).trans_eq
      (by field_simp; ring)
  · intro C
    rw [add_sub_add_comm, add_sub_add_left_eq_sub]
    exact (abs_add_le _ _).trans (add_le_add hw hsl)

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.heat_bounds
