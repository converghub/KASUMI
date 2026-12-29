import ImpactReinforcedShearSet
import ImpactReinforcedAlignment
import ImpactReinforcedCompatible

/-! Exact joint observation criterion for arbitrary sets of volume
and shear tests. The additive caloric correction is certified on one
fixed rig. The elastic substitution works on the whole drive family. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig)

variable {α : Type}

structure JointFit (r : Rig) (plan : Laboratory r → Survey α) (V T : Set ℝ)
    (Q : Bool → ℝ) (ε w : ℝ) (S : Material) (f : ℝ → ℝ) (m : ℝ) : Prop where
  twin : Twin r w S
  close : Close S (baseline r) ε
  volumes : PreservedVolumes r V ε f
  shears : SameShear r T S
  measurements : laboratory r S = laboratory r (baseline r)
  adaptive : report r plan S = report r plan (baseline r)
  normal : AxialData r S f Q m
  solutions : ∀ p c, Realized r p c w S
  transverse : ∀ p c v x, Boost.pull v x ∈ Rim.domain r c → 1 < Boost.pull v x 2 → ∀ i,
    Transverse ((select (translated r p c v S) x).phase i) x (2*w*r.d.k)

variable {r : Rig} {plan : Laboratory r → Survey α} {V T : Set ℝ}
  {Q : Bool → ℝ} {ε w m : ℝ} {S : Material} {f : ℝ → ℝ}

theorem required (h : JointFit r plan V T Q ε w S f m) :
    (∀ j, relaxationGap r j < Q j) ∧ Identified r V Q ∧ (Accumulates T 0 → w = weight r) := by
  have hc : ContDiff ℝ 2 f := h.volumes.small.smooth.of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  exact ⟨spectrum_necessary h.twin h.normal hc,
    recovered h.twin h.normal hc (fun _ ht => (h.volumes.measured _ ht).2),
    fun ht => shear_forced h.twin ht h.shears⟩

theorem designed (plan : Laboratory r → Survey α) (hε : 0 < ε)
    (hQ : ∀ j, relaxationGap r j < Q j) (hv : Identified r V Q)
    (ht : Accumulates T 0 → w = weight r)
    (hw : max (weight r) (chartWeight r (commonFloor r Q)) ≤ w) :
    ∃ A g, JointFit r plan V T Q ε w A g (resizedMargin r (commonFloor r Q)) := by
  obtain ⟨A,h,hc,hs,hl,ha⟩ := (shear_criterion plan hε).mpr ⟨(le_max_left _ _).trans hw,ht⟩
  obtain ⟨g,hg,hi⟩ := choose_chart_when hv hε
  exact ⟨A,g,h,hc,hg,hs,hl,ha,spectrum_sufficient hQ h ((le_max_right _ _).trans hw) hi,
    realized h,fun p c v _ hx hy i => moving_response h p c v hx hy i⟩

theorem joint_above (plan : Laboratory r → Survey α) (hε : 0 < ε)
    (hQ : ∀ j, relaxationGap r j < Q j) (hv : Identified r V Q)
    (ht : ¬ Accumulates T 0) (L : ℝ) :
    ∃ w S f, JointFit r plan V T Q ε w S f (resizedMargin r (commonFloor r Q)) ∧
      L < 2*w*r.d.k := by
  let H := max (weight r) (chartWeight r (commonFloor r Q))
  let w := max H (L / (2*r.d.k)) + 1
  have hn : max H (L / (2*r.d.k)) < w := lt_add_one _
  have hw : H ≤ w := (le_max_left _ _).trans hn.le
  have hL := (div_lt_iff₀' (mul_pos zero_lt_two r.d.stiffness)).mp
    ((le_max_right _ _).trans_lt hn)
  obtain ⟨A,g,h⟩ := designed (T := T) plan hε hQ hv (fun h => False.elim (ht h)) hw
  exact ⟨w,A,g,h,by linarith only [hL]⟩

theorem complete_identification (h : JointFit r plan V T Q ε w S f m) (M : ℝ)
    (hV : swept r M ⊆ V) (ht : Accumulates T 0) :
    Q = uncorrected r ∧ w = weight r := by
  obtain ⟨_,hv,hs⟩ := required h
  refine ⟨funext fun j => hv j ?_,hs ht⟩
  have hm : swept r M \ {site r j} ⊆ V \ {site r j} := fun _ h₀ => ⟨hV h₀.1,h₀.2⟩
  exact closure_mono hm (swept_cluster r M (family_self r) j)

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.required
#print axioms Kasumi.Impact.Atlas.Reinforced.designed
#print axioms Kasumi.Impact.Atlas.Reinforced.joint_above
#print axioms Kasumi.Impact.Atlas.Reinforced.complete_identification
