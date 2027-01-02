import medium_ann_gas

/-! Work and energy carried through a moving concentric ring, per radian
and per unit axial length. The axial kinetic energy is treated separately. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Material MeasureTheory Set
open Driven (normalWork normalEnergy)

variable {a b K x : ℝ} {R V : ℝ → ℝ}

theorem layer_continuity (hl : ∀ x ∈ Icc a b, Layer K R V x)
    (hz : ∀ x ∈ Icc a b, (V x-2*x)^2 < K * R x) :
    ContinuousOn R (Icc a b) ∧ ContinuousOn V (Icc a b) ∧
      ContinuousOn (deriv V) (Icc a b) := by
  have hc (x) (hx : x ∈ Icc a b) : ContinuousAt R x ∧ ContinuousAt V x := by
    obtain ⟨_,_,_,_,hr,hv,_⟩ := hl x hx
    exact ⟨hr.continuousAt,hv.continuousAt⟩
  have hr : ContinuousOn R (Icc a b) := fun x h => (hc x h).1.continuousWithinAt
  have hv : ContinuousOn V (Icc a b) := fun x h => (hc x h).2.continuousWithinAt
  have hw : ContinuousOn (fun x => V x-2*x) (Icc a b) :=
    hv.sub (continuousOn_const.mul continuousOn_id)
  have hx : ContinuousOn (fun x => R x*V x/x) (Icc a b) :=
    (hr.mul hv).div continuousOn_id (fun t ht => (hl t ht).1.ne')
  refine ⟨hr,hv,?_⟩
  refine ContinuousOn.congr
    (f := fun x => ((V x-2*x)*V x-2*K*R x-K*(R x*V x/x))/(K*R x-(V x-2*x)^2))
    ((((hw.mul hv).sub (continuousOn_const.mul hr)).sub (continuousOn_const.mul hx)).div
    ((continuousOn_const.mul hr).sub (hw.pow 2)) (fun t ht => (sub_pos.mpr (hz t ht)).ne')) ?_
  intro t ht
  obtain ⟨_,_,r,v,_,hd,hm,hf⟩ := hl t ht
  rw [hd.deriv]
  apply (eq_div_iff (sub_pos.mpr (hz t ht)).ne').mpr
  linear_combination K * hm - (V t-2*t) * hf

theorem integrated_rates (h : Layer K R V x) :
    HasDerivAt (fun s => s*normalWork K R V s)
      (-8*(x*(R x*(V x)^2/2)) - (-(K*(R x)^2/2) * (x*deriv V x+V x))) x ∧
    HasDerivAt (fun s => s*normalEnergy K R V s)
      (-8*(x*(R x*(V x)^2/2 + K*(R x)^2/2))) x := by
  obtain ⟨hx,_,r,v,hr,hv,hm,hf⟩ := h
  have hR : x*((V x-2*x)*r + R x*v) = -2*x*R x - R x*V x := by
    rw [hm]
    field_simp
    ring
  have hw := hv.sub ((hasDerivAt_id' x).const_mul 2)
  have hp := ((hr.pow 2).const_mul K).div_const 2
  have hk := (hr.mul (hv.pow 2)).div_const 2
  have hn := (hw.mul hk).add (hv.mul hp)
  rw [hv.deriv]
  refine ⟨((hasDerivAt_id' x).mul hn).congr_deriv ?_,
    ((hasDerivAt_id' x).mul (hn.add (hw.mul hp))).congr_deriv ?_⟩
  · dsimp
    linear_combination (V x)^2/2 * hR + x * R x * V x * hf
  · dsimp
    linear_combination ((V x)^2/2+K*R x) * hR + x * R x * V x * hf

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.layer_continuity
#print axioms Kasumi.FreeBoundary.Medium.Annulus.integrated_rates
