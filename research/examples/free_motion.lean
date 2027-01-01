import free_bootstrap
import free_jac
import free_lifespan

/-! A sharp time interval for deforming interfaces with nonuniform drift.
The proof excludes collapse by the determinant of the limiting flight,
even when different particles have different limiting positions. -/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled hiding elastic
open Set MeasureTheory

variable {m n : Motion} {d : Drift} {b : Body} {c t T : ℝ}

namespace Motion.Flow

theorem no_collapse (h : m.Flow b d c T) (hq : d.quiet b) (hb : b.region.Nonempty)
    (ht : t ∈ Icc 0 T) (hz : dilation c t = 0) : False := by
  have hlt : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; simp [dilation] at hz)
  have hc : c < 0 := by
    by_contra! ha
    unfold dilation at hz
    linarith [mul_nonneg ha ht.1]
  have hp (u) (hu : u ∈ Ico 0 t) : 0 < dilation c u := by
    unfold dilation at *
    linarith [mul_lt_mul_of_neg_left hu.2 hc]
  have he : EqOn (m.pos t) ((d.flight c).pos t) b.region := by
    intro x hx
    have a : EqOn (fun s => m.pos s x) (fun s => (d.flight c).pos s x) (Ico 0 t) :=
      fun u hu => (h.trajectory hq ⟨hu.1,hu.2.le.trans ht.2⟩ (hp _ hu) hx).1
    have hl : Continuous (fun s => m.pos s x) :=
      h.joint.comp (continuous_id.prodMk continuous_const)
    have hr : Continuous (fun s => (d.flight c).pos s x) := by
      simp only [Drift.flight,dilation]
      fun_prop
    exact a.of_subset_closure hl.continuousOn hr.continuousOn Ico_subset_Icc_self
      (by rw [closure_Ico hlt.ne]) (right_mem_Icc.mpr ht.1)
  have hr := h.regular t ht
  have hg := d.gradient_recovery hr he
  have bad : (fun _ : Vec => (0:ℝ)) =ᵐ[b.vol] (fun _ => 1) := by
    filter_upwards [hr.orientation,hg] with x hx ha
    rw [ha.2,hz] at hx
    norm_num at hx
  obtain ⟨x,hx⟩ := hb
  exact zero_ne_one (Measure.eqOn_of_ae_eq (μ := volume) (s := b.region)
    bad continuousOn_const continuousOn_const b.full hx)

theorem horizon (h : m.Flow b d c T) (hq : d.quiet b)
    (hb : b.region.Nonempty) (hT : 0 ≤ T) : 0 < dilation c T := by
  by_contra! hn
  have hd : ContinuousOn (dilation c) (Icc 0 T) :=
    fun u _ => (dilation_rate c u).continuousAt.continuousWithinAt
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc' hT hd
    (show (0:ℝ) ∈ Icc (dilation c T) (dilation c 0) from ⟨hn,by simp [dilation]⟩)
  exact h.no_collapse hq hb hs hz

theorem placement (h : m.Flow b d c T) (hq : d.quiet b) (ht : t ∈ Icc 0 T)
    (hp : 0 < dilation c t) :
    EqOn (m.pos t) ((d.flight c).pos t) b.region ∧ EqOn (m.vel t) (d.launch c) b.region :=
  ⟨fun _ hx => (h.trajectory hq ht hp hx).1,fun _ hx => (h.trajectory hq ht hp hx).2⟩

theorem same_fields (h : m.Flow b d c T) (k : n.Flow b d c T)
    (hq : d.quiet b) (hb : b.region.Nonempty) (ht : t ∈ Icc 0 T) :
    EqOn (m.pos t) (n.pos t) b.region ∧ EqOn (m.vel t) (n.vel t) b.region ∧
      m.F t =ᵐ[b.vol] n.F t ∧ m.J t =ᵐ[b.vol] n.J t := by
  have hp := positive_before (h.horizon hq hb (ht.1.trans ht.2)) ht
  obtain ⟨ha,hv⟩ := h.placement hq ht hp
  obtain ⟨ka,kv⟩ := k.placement hq ht hp
  have hg := d.gradient_recovery (h.regular t ht) ha
  have kg := d.gradient_recovery (k.regular t ht) ka
  refine ⟨ha.trans ka.symm,hv.trans kv.symm,?_,?_⟩
  · filter_upwards [hg,kg] with x hx hy using hx.1.trans hy.1.symm
  · filter_upwards [hg,kg] with x hx hy using hx.2.trans hy.2.symm

theorem transported (h : m.Flow b d c T) (hq : d.quiet b) (ht : t ∈ Icc 0 T)
    (hp : 0 < dilation c t) {S U : Set Vec} (hs : S ⊆ b.region) (hu : U ⊆ b.region) :
    InjOn (m.pos t) b.region ∧
      frontier (m.pos t '' S) ∩ frontier (m.pos t '' U) =
        m.pos t '' (frontier S ∩ frontier U) ∧
      (MeasurableSet S → volume (m.pos t '' S) = ENNReal.ofReal (dilation c t ^ 3) * volume S) := by
  have ha := (h.placement hq ht hp).1
  have hi : frontier S ∩ frontier U ⊆ b.region :=
    inter_subset_left.trans (frontier_subset_closure.trans
      (closure_minimal hs b.compact.isClosed))
  rw [Set.image_congr (ha.mono hs),Set.image_congr (ha.mono hu),Set.image_congr (ha.mono hi)]
  exact ⟨fun _ hx _ hy e => d.flight_injective hp.ne'
    ((ha hx).symm.trans (e.trans (ha hy))),d.flight_interface hp.ne' _ _,d.flight_volume hp⟩

end Motion.Flow

theorem flow_iff (hq : d.quiet b) (hb : b.region.Nonempty) (hT : 0 ≤ T) :
    (∃ m : Motion, m.Flow b d c T) ↔ 0 < dilation c T :=
  ⟨fun ⟨_,h⟩ => h.horizon hq hb hT,
    fun hp => ⟨d.flight c,d.flight_flow b c T (Drift.quiet_ae b d hq) fun _ => positive_before hp⟩⟩

end Kasumi.FreeBoundary
end
#print axioms Kasumi.FreeBoundary.Motion.Flow.no_collapse
#print axioms Kasumi.FreeBoundary.Motion.Flow.horizon
#print axioms Kasumi.FreeBoundary.Motion.Flow.placement
#print axioms Kasumi.FreeBoundary.Motion.Flow.same_fields
#print axioms Kasumi.FreeBoundary.Motion.Flow.transported
#print axioms Kasumi.FreeBoundary.flow_iff
