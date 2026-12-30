import ImpactRimMesh

/-! Both sides of the wave see the same transverse cuts, including at
the intersection of the moving shock and the cylindrical sheet. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) (x : X) (y : Vec)

theorem below (hx : level (graph c) x ≤ 0) : x 2 < 0 := by
  rw [level_eq,sub_nonpos] at hx
  exact hx.trans_lt ((Cylinder.height_lt c.R c.radius _).trans (neg_lt_zero.mpr one_pos))

theorem arc_look (D s : ℝ) :
    look (shock D) (graph c) s y = level (graph c) (face (shock D) y) := by
  have he : dx (shock D).n (level (graph c)) (face (shock D) y) = 0 := by
    have h := Surface.tangent_level (sheet c) 1 (face (shock D) y)
    rw [sheet,Cylinder.flat _ _ _ 1 (by decide),neg_zero] at h
    exact h
  unfold look
  split
  · rename_i h
    rw [he,mul_zero,h]
  rfl

theorem neighbour (s : ℝ) : near (plane 0) s (lower r f c j) y = air r j f := by
  have h : ¬ level (graph c) (face (plane 0) y) ≤ 0 := by
    intro h
    have hh := below c _ h
    rw [Rail.plane_height] at hh
    exact lt_irrefl _ hh
  simp only [lower,near,look,if_neg (not_le.mp h).ne',if_neg h]

theorem adjacent (s : ℝ) :
    near (shock r.D) s (stack r f c j) y =
      if level (graph c) (face (shock r.D) y) ≤ 0 then liquid r f c j
      else near (shock r.D) s (Rail.stack r f j) y := by
  rw [Rail.adjacent]
  simp only [stack,lower,top,near,Rail.plane_look,sub_nonpos,arc_look]
  by_cases h : level (graph c) (face (shock r.D) y) ≤ 0
  · rw [if_pos (below c _ h).le,if_pos h,if_pos h]
  simp only [if_neg h]

theorem arc_join (hy : |y 2| < c.R/2) :
    Rail.Adjoins (graph c) (face (graph c) y) (liquid r f c j) (air r j f) (cap c y) := by
  have h := Surface.frame (sheet c) y
  rw [sheet,Cylinder.stationary] at h
  have hk : -(c.σ * Surface.curvature (sheet c) y) = gap c := by
    rw [sheet,Cylinder.curvature_eq _ _ _ hy,gap]
    ring
  have hw := Offset.wall (gap c) f f r.p (sideState r j) r.D (face (graph c) y)
    h.unit (Cylinder.tangent _ _ _) c.tension.le hk
  exact fun _ => ⟨fun _ => rfl,Flow.Joint.moving h hw,
    fun _ hs => False.elim (Bool.false_ne_true hs)⟩

theorem at_arc (hy : |y 2| < c.R/2) :
    Flow.Contacts (loads r f c) (arcFace r f c j y) :=
  Rail.contacts (arc_join r f c j y hy) (fun n => arc_load r f c n j y)

theorem at_slip : Flow.Contacts (loads r f c) (slipFace r j y) :=
  Rail.contacts (Rail.slip_join r j (face (plane 1) y) (Rail.plane_height _ _))
    (fun n => slip_load r f c n j y)

theorem at_free : Flow.Contacts (loads r f c) (freeFace r f c j y) := by
  apply Rail.contacts _ (fun n => free_load r f c n j y)
  change Rail.Adjoins (plane 0) (face (plane 0) y)
    (near (plane 0) (-1) (lower r f c j) y) (near (plane 0) 1 (top r j) y) Flow.silent
  rw [neighbour,Rail.neighbour]
  exact Rail.free_join r f j _ (Rail.plane_height _ _)

theorem at_front (hy : face (shock r.D) y 2 < 2) :
    Flow.Contacts (loads r f c) (longitudinalFace r f c y) := by
  apply Rail.contacts _ (fun n => front_load r f c n y)
  change Rail.Adjoins (shock r.D) (face (shock r.D) y)
    (near (shock r.D) (-1) (stack r f c false) y)
    (near (shock r.D) 1 (stack r f c true) y) _
  rw [adjacent,adjacent,wave]
  split
  · exact Offset.front _ _ _ _ _ (gap_pos c).le
  rw [Rail.adjacent,Rail.adjacent,Rail.wave]
  split
  · exact Rail.gas_join r f _
  split
  · exact Rail.material_join r false _ hy
  exact Rail.material_join r true _ hy

theorem extend {P : Flow.State Bool → Prop}
    (h : Every P (Rail.mesh r f)) (hl : ∀ k, P (liquid r f c k)) :
    Every P (mesh r f c) :=
  ⟨⟨⟨hl _,h.1.1⟩,h.1.2⟩,⟨⟨hl _,h.2.1⟩,h.2.2⟩⟩

theorem smooth : Flow.SmoothFlux (mesh r f c) :=
  fun n q => extend r f c (Rail.smooth r f n q)
    (fun _ => Offset.region_smooth _ _ _ _ _ n q)

theorem actual (hx : x ∈ domain r c) : Flow.Interior (select (mesh r f c) x) x :=
  every_select (extend r f c (P := fun m => Flow.Interior m x)
    (Rail.regions r f (fun _ => ⟨Film.mirror_system (Crossing.equations f r.p _ r.D x),
      fun _ h => False.elim (Bool.false_ne_true h)⟩)
      (fun _ _ => Rail.interior _ _ _ _ _ x hx.1)) (fun _ => Offset.interior _ _ _ _ _ x)) x

theorem stack_contacts {A : Set X} (ha : A ⊆ domain r c) :
    OnEdges (Flow.Contacts (loads r f c)) (stack r f c j) A := by
  refine ⟨⟨trivial,trivial,Eventually.of_forall fun z hz => at_arc r f c j z ?_⟩,
    ⟨trivial,trivial,Eventually.of_forall fun z _ => at_slip r f c j z⟩,
    Eventually.of_forall fun z _ => at_free r f c j z⟩
  have he : |face (graph c) z 3| < c.R/2 := (ha hz.1).2
  rwa [face_z] at he

theorem restricted {A : Set X} (ha : A ⊆ domain r c) :
    Flow.CoupledLaw (mesh r f c) (loads r f c) A :=
  ⟨Eventually.of_forall fun z hz => actual r f c z (ha hz),
    stack_contacts r f c false (inter_subset_left.trans ha),
    stack_contacts r f c true (inter_subset_left.trans ha),
    Eventually.of_forall fun z hz => at_front r f c z (ha hz).1.2.2⟩

theorem law : Flow.CoupledLaw (mesh r f c) (loads r f c) (domain r c) :=
  restricted r f c Subset.rfl

theorem distribution : Flow.Distribution (mesh r f c) (loads r f c) (domain r c) :=
  Flow.distributional (smooth r f c) (law r f c)

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.below
#print axioms Kasumi.Impact.Atlas.Rim.arc_look
#print axioms Kasumi.Impact.Atlas.Rim.neighbour
#print axioms Kasumi.Impact.Atlas.Rim.adjacent
#print axioms Kasumi.Impact.Atlas.Rim.arc_join
#print axioms Kasumi.Impact.Atlas.Rim.at_arc
#print axioms Kasumi.Impact.Atlas.Rim.at_slip
#print axioms Kasumi.Impact.Atlas.Rim.at_free
#print axioms Kasumi.Impact.Atlas.Rim.at_front
#print axioms Kasumi.Impact.Atlas.Rim.extend
#print axioms Kasumi.Impact.Atlas.Rim.smooth
#print axioms Kasumi.Impact.Atlas.Rim.actual
#print axioms Kasumi.Impact.Atlas.Rim.stack_contacts
#print axioms Kasumi.Impact.Atlas.Rim.restricted
#print axioms Kasumi.Impact.Atlas.Rim.law
#print axioms Kasumi.Impact.Atlas.Rim.distribution
