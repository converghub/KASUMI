import traction_scale
import traction_frozen
import free_motion

/-! Moving-frame tests are consequences of the original balances
and joint continuity. The competitor need not have an acceleration. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic
open Set MeasureTheory Filter Metric
open scoped Topology

variable {m n : Motion} {b : Body} {c t T : ℝ} {d : Drift}

theorem moving_mass (hr : m.Regular b c t) (hm : m.Mass b t)
    (hc : Continuous (fun p : ℝ × Vec => m.pos p.1 p.2))
    (ht : 0 < dilation c t) : m.FrameMass b c t := by
  intro f hf
  let F := fun s (q : ℝ) x => f (q • m.pos s x)
  let D := fun s (q : ℝ) x => fderiv ℝ f (q • m.pos s x) (m.pos s x)
  have hF (s q : ℝ) : Continuous (F s q) :=
    hf.continuous.comp ((hc.comp (continuous_const.prodMk continuous_id)).const_smul q)
  have hh := moving_integral (b := b) (F := F) (D := D) (fixed_mass (c := c) hm hf)
    ((dilation_rate c t).inv ht.ne') (fun s q x => scaled_deriv hf q (m.pos s x))
    hF (parameter_cont hc hf)
  exact hh.congr_deriv (scale_combine hr ht (A := fun x => fderiv ℝ f (m.Y c t x))
    ((hf.continuous_fderiv le_rfl).comp (hr.position.const_smul _)))

theorem moving_momentum (hr : m.Regular b c t) (hm : m.Mass b t) (hp : m.Momentum b c t)
    (hc : Continuous (fun p : ℝ × Vec => m.pos p.1 p.2))
    (hv : Continuous (fun p : ℝ × Vec => m.vel p.1 p.2))
    (ht : 0 < dilation c t) : m.FrameMomentum b c t := by
  intro f hf
  obtain ⟨hi,hj,hh⟩ := fixed_momentum hr hm hp hc hv ht hf
  refine ⟨hi,hj,?_⟩
  let F := fun s (q : ℝ) x => pair (m.Z c s x) (f (q • m.pos s x))
  let D := fun s (q : ℝ) x => pair (m.Z c s x) (fderiv ℝ f (q • m.pos s x) (m.pos s x))
  have hz := Z_cont m c hc hv
  have hF (s q : ℝ) : Continuous (F s q) :=
    Motion.pair_continuity (hz.comp (continuous_const.prodMk continuous_id))
      (hf.continuous.comp ((hc.comp (continuous_const.prodMk continuous_id)).const_smul q))
  have hD : Continuous (fun p : (ℝ × ℝ) × Vec => D p.1.1 p.1.2 p.2) :=
    Motion.pair_continuity (hz.comp (continuous_fst.fst.prodMk continuous_snd))
      (parameter_cont hc hf)
  have hq (s q : ℝ) (x : Vec) : HasDerivAt (fun r => F s r x) (D s q x) q := by
    have hd := (dotMap (m.Z c s x)).hasFDerivAt.comp_hasDerivAt q (scaled_deriv hf q (m.pos s x))
    simpa only [Function.comp_def,dot_apply,F,D] using hd
  have he := moving_integral (b := b) (F := F) (D := D) hh
    ((dilation_rate c t).inv ht.ne') hq hF hD
  let A := fun x => (dotMap (m.Z c t x)).comp (fderiv ℝ f (m.Y c t x))
  have hA : Continuous A :=
    (dot_cont.comp (hz.comp (continuous_const.prodMk continuous_id))).clm_comp
      ((hf.continuous_fderiv le_rfl).comp (hr.position.const_smul _))
  have hl := scale_combine hr ht hA
  simp only [A,ContinuousLinearMap.comp_apply,dot_apply] at hl
  refine he.congr_deriv ?_
  simp only [D,Motion.flux,Motion.Y] at hl ⊢
  linarith only [hl]

theorem frame_of_balance (h : m.Balance b c T 0) (hi : EqOn (m.pos 0) id b.region)
    (hs : EqOn (m.vel 0) (d.launch c) b.region)
    (hc : Continuous (fun p : ℝ × Vec => m.pos p.1 p.2))
    (hv : Continuous (fun p : ℝ × Vec => m.vel p.1 p.2)) : m.Flow b d c T :=
  ⟨h,fun _ hx => hi hx,fun _ hx => hs hx,hc,
    fun t ht => moving_mass (h.regular t ht) (h.mass t ht) hc,
    fun t ht => moving_momentum (h.regular t ht) (h.mass t ht) (h.momentum t ht) hc hv⟩

structure Evolution (m : Motion) (b : Body) (c T : ℝ) (u : Vec → Vec) : Prop
    extends m.Balance b c T 0 where
  start : EqOn (m.pos 0) id b.region
  speed : EqOn (m.vel 0) u b.region
  pos : Continuous (fun p : ℝ × Vec => m.pos p.1 p.2)
  vel : Continuous (fun p : ℝ × Vec => m.vel p.1 p.2)

theorem evolution_flow (h : Evolution m b c T (d.launch c)) : m.Flow b d c T :=
  frame_of_balance h.toBalance h.start h.speed h.pos h.vel

theorem quiet_flight {d : Drift} (hq : d.quiet b) (hp : 0 < dilation c T) :
    Evolution (d.flight c) b c T (d.launch c) := by
  have h := d.flight_flow b c T (Drift.quiet_ae b d hq) (fun _ => positive_before hp)
  exact ⟨h.toBalance,fun _ hx => h.start _ hx,fun _ hx => h.speed _ hx,h.joint,
    ((continuous_id.const_smul c).add d.smooth.continuous).comp continuous_snd⟩

theorem drift_interval (hq : d.quiet b) (hb : b.region.Nonempty) (hT : 0 ≤ T) :
    (∃ m : Motion, Evolution m b c T (d.launch c)) ↔ 0 < dilation c T := by
  constructor
  · rintro ⟨m,h⟩
    exact (evolution_flow h).horizon hq hb hT
  · exact fun hp => ⟨_,quiet_flight hq hp⟩

theorem evolution_unique (hq : d.quiet b) (hb : b.region.Nonempty)
    (hm : Evolution m b c T (d.launch c)) (hn : Evolution n b c T (d.launch c))
    (ht : t ∈ Icc 0 T) :
    EqOn (m.pos t) (n.pos t) b.region ∧ EqOn (m.vel t) (n.vel t) b.region ∧
      m.F t =ᵐ[b.vol] n.F t ∧ m.J t =ᵐ[b.vol] n.J t :=
  (evolution_flow hm).same_fields (evolution_flow hn) hq hb ht

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.moving_mass
#print axioms Kasumi.FreeBoundary.Traction.moving_momentum
#print axioms Kasumi.FreeBoundary.Traction.frame_of_balance
#print axioms Kasumi.FreeBoundary.Traction.evolution_flow
#print axioms Kasumi.FreeBoundary.Traction.quiet_flight
#print axioms Kasumi.FreeBoundary.Traction.drift_interval
#print axioms Kasumi.FreeBoundary.Traction.evolution_unique
