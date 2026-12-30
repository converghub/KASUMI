import ImpactRimEntropyTrace

/-! The downstream slip plane is visible from every neighbourhood
in the upper wake. A negative entropy jump there is detected by a
compact nonnegative test, even in an arbitrarily short time window. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) (i : Bool) (y : Vec)

def upperWake := side (shock r.D) 1 ∩ side (plane 0) 1

theorem wake_open : IsOpen (upperWake r) := (side_open _ _).inter (side_open _ _)

theorem wake_jump {A : Set X} (ha : IsOpen A) {C : Flow.State Bool → Current}
    (hc : Smooth (mesh r f c) C)
    (h : ∀ ψ, Test ψ → 0 ≤ ψ → tsupport ψ ⊆ A ∩ upperWake r →
      (∫ z, Wedge.work ψ (readout (mesh r f c) C) z) ≤ 0)
    (hy : face (plane 1) y ∈ A ∩ upperWake r) :
    0 ≤ jump C (slipFace r true y) := by
  have ht : Smooth (top r true) C := hc.2.2
  let H : Scalar := normal C (plane 1) (layers r true true) -
    normal C (plane 1) (layers r false true)
  have hh : Continuous H := by
    have hl : Continuous (normal C (plane 1) (layers r false true)) :=
      (smooth_normal ht (plane 1)).1
    have hr : Continuous (normal C (plane 1) (layers r true true)) :=
      (smooth_normal ht (plane 1)).2
    exact hr.sub hl
  refine detect_jump (plane 1) (ha.inter (wake_open r))
    (select_nice (density_nice ht)) hh ?_ y hy
  intro ψ hp hn hs
  have ha₁ : Function.support ψ ⊆ side (shock r.D) 1 :=
    fun _ hx => (hs (subset_tsupport ψ hx)).2.1
  have ha₂ : Function.support ψ ⊆ side (plane 0) 1 :=
    fun _ hx => (hs (subset_tsupport ψ hx)).2.2
  have he := (global_weak hc).equation ψ hp
  have he' : account (density C) (jump C) (mesh r f c) ψ =
      account (density C) (jump C) (top r true) ψ := by
    rw [mesh,test_right _ _ _ _ ha₁,stack,test_right _ _ _ _ ha₂]
  rw [he',decompose (density_nice ht) _ (nice hp.smooth.continuous) hp.cpt] at he
  have hp' : surface (top r true) (jump C) ψ = area (plane 1) (H ∘ face (plane 1)) ψ := by
    rw [top,surface_split,surface_leaf,surface_leaf,zero_add,zero_add]
    rfl
  rw [hp'] at he
  have h0 := h ψ hp hn hs
  unfold bulk at he
  linarith only [he,h0]

def wakeWindow (T : ℝ) := (domain r c ∩ {z : X | z 0 < T}) ∩ upperWake r

open scoped Topology

theorem wake_violation {C : Flow.State Bool → Current} {F : Current}
    (hsmooth : Smooth (mesh r f c) C)
    (hwork : ∀ ψ, tsupport ψ ⊆ domain r c →
      Wedge.work ψ (readout (mesh r f c) C) = Wedge.work ψ F)
    (hjump : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v, face (plane 1) v 0 = t →
      jump C (slipFace r true v) < 0)
    {T : ℝ} (hT : 0 < T) :
    ∃ φ, Test φ ∧ 0 ≤ φ ∧ tsupport φ ⊆ wakeWindow r c T ∧
      0 < ∫ x, Wedge.work φ F x := by
  by_contra! h
  have ho : IsOpen (domain r c ∩ {z : X | z 0 < T}) :=
    (open_domain r c).inter (isOpen_lt (continuous_apply _) continuous_const)
  obtain ⟨t,hn,ht,ht'⟩ := (hjump.and
    (Ioo_mem_nhdsGT (lt_min hT (div_pos r.d.viscosity r.d.stiffness)))).exists
  let z : Vec := ![t,r.D*t+1,0]
  let w := face (plane 1) z
  have hw : w = ![t,r.D*t+1,1,0] := Curved.wall_face _ _
  have hs : w ∈ wakeWindow r c T := by
    rw [hw]
    refine ⟨⟨⟨⟨ht,(lt_div_iff₀' r.d.stiffness).mp (lt_min_iff.mp ht').2,
      one_lt_two⟩,?_⟩,(lt_min_iff.mp ht').1⟩,?_⟩
    · change |(0 : ℝ)| < c.R/2
      rw [abs_zero]
      exact half_pos c.radius
    simp [upperWake,side,Curved.shock_level,Rail.plane_level]
  have hj : 0 ≤ jump C (slipFace r true z) := by
    apply wake_jump r f c z ho hsmooth _ hs
    intro ψ hp hψ hk
    rw [hwork ψ (hk.trans (inter_subset_left.trans inter_subset_left))]
    exact h ψ hp hψ hk
  exact not_lt.mpr hj (hn z (show w 0 = t by rw [hw]; rfl))

theorem violating_probe (hc : r.d.V < Rail.criticalSlip r) {T : ℝ} (hT : 0 < T) :
    ∃ φ, Test φ ∧ 0 ≤ φ ∧ tsupport φ ⊆ wakeWindow r c T ∧
      0 < ∫ x, Wedge.work φ (entropyFlux r f c false) x := by
  refine wake_violation r f c (entropy_smooth false r f c)
    (fun _ hs => continued_work r f c false hs) ?_ hT
  filter_upwards [Rail.slip_entropy_below r hc] with t ht
  intro v hv
  rw [continued_jump _ _ _ _ (show point (slipFace r true v) 2 ≤ 2 from
    (Rail.plane_height v 1).trans_le one_lt_two.le),slip_entropy]
  exact ht _ hv (Rail.plane_height _ _)

theorem second_law_iff : SecondLaw r f c ↔ Rail.criticalSlip r ≤ r.d.V := by
  refine ⟨fun h => ?_,second_law r f c⟩
  by_contra! hc
  obtain ⟨φ,hp,hn,hs,he⟩ := violating_probe r f c hc one_pos
  exact not_lt.mpr (h false φ hp hn (hs.trans (inter_subset_left.trans inter_subset_left))) he

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.wake_open
#print axioms Kasumi.Impact.Atlas.Rim.wake_jump
#print axioms Kasumi.Impact.Atlas.Rim.wake_violation
#print axioms Kasumi.Impact.Atlas.Rim.violating_probe
#print axioms Kasumi.Impact.Atlas.Rim.second_law_iff
