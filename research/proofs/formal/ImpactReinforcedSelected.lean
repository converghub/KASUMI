import ImpactReinforcedElliptic

/-! Connection to the state actually selected in a cell. Traces
on the two sides of the shock are controlled even when the shock and
the sliding contact intersect. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig phase angle tilt stretchJ entropy thermalEOS)
open Crossing (Profile)
open Interface.Germ (Agrees)

variable (r : Rig) (f : Profile) (c : Rim.Arc) (w : ℝ) (x : X) (i : Bool)

def sideIndex : Bool := if level (Curved.shock r.D) x ≤ 0 then false else true

theorem rail_solid : ((select (rail r f w) x).phase i).solid = true ↔ 1 < x 2 := by
  rw [rail,select_mesh]
  change ((select (Rail.mesh r f) x).phase i).solid = true ↔ _
  simp only [Rail.mesh,Rail.stack,Rail.top,select,Rail.plane_level,sub_nonpos]
  split_ifs
  all_goals first
    | exact iff_of_false Bool.false_ne_true (by linarith)
    | exact iff_of_true rfl (by linarith)

theorem rim_solid : ((select (rim r f c w) x).phase i).solid = true ↔ 1 < x 2 := by
  rw [rim,select_mesh]
  change ((select (Rim.mesh r f c) x).phase i).solid = true ↔ _
  simp only [Rim.mesh,Rim.stack,Rim.lower,Rail.top,select,Rail.plane_level,sub_nonpos]
  split_ifs
  all_goals first
    | exact iff_of_false Bool.false_ne_true (by linarith)
    | exact iff_of_true rfl (by linarith)

theorem rail_select (hy : 1 < x 2) :
    select (rail r f w) x = layers r w (sideIndex r x) := by
  rw [rail,select_mesh]
  simp only [Rail.mesh,Rail.stack,Rail.top,select,Rail.plane_level,sub_nonpos,
    if_neg hy.not_le,if_neg (zero_lt_one.trans hy).not_le,sideIndex]
  split <;> rfl

theorem rim_select (hy : 1 < x 2) :
    select (rim r f c w) x = layers r w (sideIndex r x) := by
  rw [rim,select_mesh]
  simp only [Rim.mesh,Rim.stack,Rail.top,select,Rail.plane_level,sub_nonpos,
    if_neg hy.not_le,if_neg (zero_lt_one.trans hy).not_le,sideIndex]
  split <;> rfl

def StableAt (b : Body) :=
  b.solid = true ∧ b.W = (material r w).W ∧ b.P = (material r w).P ∧
  b.ρ x * jac (b.F x) = r.o.ρ ∧
  ∀ (hx : x 2 < 2) (u : Interface.Caloric),
    Agrees (thermalEOS (phase r true (sideIndex r x)).g (Rail.factor_pos i x hx)) u
      (Interface.volume b x) (entropy (phase r true (sideIndex r x)) (Rail.factor i x)) →
    Elliptic b x r.o.ρ u (entropy (phase r true (sideIndex r x)) (Rail.factor i x))
      (mixedMargin r)

def Stable (p : Flow.Mesh Bool) (A : Set X) :=
  ∀ z ∈ A, ∀ l, ((select p z).phase l).solid = true → StableAt r w z l ((select p z).phase l)

theorem selected (hw : weight r ≤ w) (hx : x ∈ Rail.domain r.d) (hy : 1 < x 2) :
    StableAt r w x i ((layers r w (sideIndex r x)).phase i) := by
  let j := sideIndex r x
  obtain ⟨ha,hb,hc⟩ := solid_material r w j i
  refine ⟨ha,hb,hc,?_,fun _ _ hu => elliptic j i hw hx (zero_lt_one.trans hy).le hu⟩
  change (phase r true j).ρ * jac (tilt (stretchJ r j) (angle r.d x)) = _
  rw [Rail.tilt_jac,Rail.phase_density,Rail.phase_mass]

theorem rail_stable (hw : weight r ≤ w) : Stable r w (rail r f w) (Rail.domain r.d) := by
  intro z hz l hs
  have hy := (rail_solid r f w z l).mp hs
  rw [rail_select r f w z hy]
  exact selected r w z l hw hz hy

theorem rim_stable (hw : weight r ≤ w) : Stable r w (rim r f c w) (Rim.domain r c) := by
  intro z hz l hs
  have hy := (rim_solid r f c w z l).mp hs
  rw [rim_select r f c w z hy]
  exact selected r w z l hw hz.1 hy

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.rail_solid
#print axioms Kasumi.Impact.Atlas.Reinforced.rim_solid
#print axioms Kasumi.Impact.Atlas.Reinforced.rail_select
#print axioms Kasumi.Impact.Atlas.Reinforced.rim_select
#print axioms Kasumi.Impact.Atlas.Reinforced.selected
#print axioms Kasumi.Impact.Atlas.Reinforced.rail_stable
#print axioms Kasumi.Impact.Atlas.Reinforced.rim_stable
