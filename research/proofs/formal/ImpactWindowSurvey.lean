import ImpactWindowMach
import ImpactReinforcedShearSet

/-! An adaptive constitutive survey may inspect the translated experiments, the full thermal germs, the merged records, and a possibly infinite set of exact shear tests before choosing its first query. Here the unreached elastic law is unknown. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

open Reinforced (Accumulates Close Reply Survey Laboratory laboratory baseline)
variable {r : Rig} {T : Set ℝ} {α : Type} {w ε : ℝ} {S : Material}

structure Dossier (r : Rig) (T : Set ℝ) where
  thermal : Calorimetry r
  histories : Profile → Rim.Arc → Reinforced.Record
  bank : Laboratory r
  shear : ℝ → ℝ → T → Reply

def sweep (r : Rig) (T : Set ℝ) (S : Material) : ℝ → ℝ → T → Reply :=
  fun J G u => Reinforced.reply r S (Reinforced.testShear (tilt J G) u.1)

def dossier (T : Set ℝ) (S : Material) (v : Models r) : Dossier r T :=
  ⟨(inspect S v).calorimetry,(inspect S v).records,laboratory r S,sweep r T S⟩

def referenceData (r : Rig) (T : Set ℝ) : Dossier r T :=
  ⟨usual r,fun p d => observed p d r,laboratory r (baseline r),sweep r T (baseline r)⟩

def output (plan : Dossier r T → Survey α) (S : Material) (v : Models r) :=
  Reinforced.run r S (plan (dossier T S v))

def standard (plan : Dossier r T → Survey α) :=
  Reinforced.run r (baseline r) (plan (referenceData r T))

def Matches (plan : Dossier r T → Survey α) (ε w : ℝ) (S : Material) :=
  Twin r w S ∧ Close S (baseline r) ε ∧ ∀ v : Models r,
    dossier T S v = referenceData r T ∧ output plan S v = standard plan

theorem dossier_eq (h : Twin r w S) (hs : Reinforced.SameShear r T S) (v : Models r) :
    dossier T S v = referenceData r T := by
  have he : sweep r T S = sweep r T (baseline r) := funext fun J => funext fun G =>
    funext fun t => hs J G t.1 t.2
  rw [dossier,identical (from_twin h) v,Reinforced.laboratory_eq h,he]
  rfl

theorem forced {plan : Dossier r T → Survey α} (h : Matches plan ε w S)
    (ht : Accumulates T 0) : w = Reinforced.weight r := by
  have hp := cap_pos r
  obtain ⟨v,_⟩ := (exact_choice (positive_solid r) (cap r/2)).mpr
    ⟨half_pos hp,half_lt_self hp⟩
  apply Reinforced.shear_forced h.1 ht
  intro J G t ht'
  exact congrArg (fun d => d.shear J G ⟨t,ht'⟩) (h.2.2 v).1

theorem matching (plan : Dossier r T → Survey α) (hε : 0 < ε) :
    (∃ S, Matches plan ε w S) ↔
    Reinforced.weight r ≤ w ∧ (Accumulates T 0 → w = Reinforced.weight r) := by
  refine ⟨fun ⟨_,h⟩ => ⟨h.1.lower,forced h⟩,fun hw => ?_⟩
  let p := fun _ : Laboratory r => plan (referenceData r T)
  obtain ⟨A,h,hd,hs,_,he⟩ := (Reinforced.shear_criterion p hε).mpr hw
  refine ⟨A,h,hd,fun v => ⟨dossier_eq h hs v,?_⟩⟩
  rw [output,dossier_eq h hs v]
  exact he

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.dossier_eq
#print axioms Kasumi.Impact.Atlas.Rail.Window.forced
#print axioms Kasumi.Impact.Atlas.Rail.Window.matching
