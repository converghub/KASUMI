import ImpactCurvedContact

/-! Loads on the moving wave are computed from the actual upstream velocity.
The sheet selects the same pressure branch in both of its traces, even under
the tie convention at the intersection. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

variable (H : Sheet) (f g : Profile) (p : Params) (D : ℝ)

def wave : Flow.Mesh Unit :=
  .split (shock D) (.leaf (region f p (up p) D)) (.leaf (region f p (down p) D))

def mesh : Flow.Mesh Unit := .split (wall H) (wave f p D) (wave g p D)

def waveEdge : Vec → Flow.Face Unit :=
  meet (shock D) (.leaf (region f p (up p) D)) (.leaf (region f p (down p) D))

def wallEdge : Vec → Flow.Face Unit := meet (wall H) (wave f p D) (wave g p D)

def loads : Flow.Loads Unit := fun e i =>
  if e.g.n = 1 then
    let u := ((e.l.phase i).v (point e) 0 - D) / p.M
    Flow.physical 1 (Crossing.reversibleFactor p*u) (Crossing.heatFactor p*u) 0 0 0
  else Flow.silent

theorem wave_load (y : Vec) (i : Unit) :
    loads p D (waveEdge f p D y) i = waveRate f p D (face (shock D) y) := by
  have h (x : X) : ((Crossing.branch f p (up p) D).v x 0 - D) / p.M = f.u (x 2) := by
    simp [Crossing.branch,Crossing.speed,Crossing.ν,up,mul_div_cancel_left₀ _
      (zero_lt_one.trans p.incident).ne']
  rw [loads,if_pos (show (waveEdge f p D y).g.n = 1 from rfl)]
  change Flow.physical 1
    (Crossing.reversibleFactor p * (((Crossing.branch f p (up p) D).v
      (face (shock D) y) 0 - D) / p.M))
    (Crossing.heatFactor p * (((Crossing.branch f p (up p) D).v
      (face (shock D) y) 0 - D) / p.M)) 0 0 0 = _
  rw [h,waveRate,Crossing.work_formula,Crossing.heat_formula]

theorem wall_load (y : Vec) (i : Unit) :
    loads p D (wallEdge H f g p D y) i = Flow.silent := by
  rw [loads,if_neg (show (wallEdge H f g p D y).g.n ≠ 1 from by
    change (2 : Slot) ≠ 1
    decide)]

theorem wave_contacts (y : Vec) : Flow.Contacts (loads p D) (waveEdge f p D y) := by
  refine ⟨fun _ _ => rfl,fun i => ⟨?_,fun _ h => False.elim (Bool.false_ne_true h)⟩⟩
  rw [wave_load]
  exact shock_joint f p D _

def atSide (x : X) := if level (shock D) x ≤ 0 then up p else down p

theorem adjacent_wave (y : Vec) (v : ℝ) :
    near (wall H) v (wave f p D) y =
      region f p (atSide p D (face (wall H) y)) D := by
  simp only [wave,near,wall_look,atSide]
  split <;> rfl

theorem wall_contacts (y : Vec) : Flow.Contacts (loads p D) (wallEdge H f g p D y) := by
  have hl : (wallEdge H f g p D y).l =
      region f p (atSide p D (face (wall H) y)) D := adjacent_wave _ _ _ _ _ _
  have hr : (wallEdge H f g p D y).r =
      region g p (atSide p D (face (wall H) y)) D := adjacent_wave _ _ _ _ _ _
  refine ⟨fun i => ?_,fun i => ?_⟩
  · rw [hl,hr]
    exact fun _ => rfl
  rw [wall_load,hl,hr]
  exact ⟨wall_joint H f g p _ D _,fun _ h => False.elim (Bool.false_ne_true h)⟩

theorem regions {P : Flow.State Unit → Prop}
    (h : ∀ (u : Profile) (s : Side), P (region u p s D)) :
    Every P (mesh H f g p D) :=
  ⟨⟨h _ _,h _ _⟩,⟨h _ _,h _ _⟩⟩

theorem law : Flow.CoupledLaw (mesh H f g p D) (loads p D) univ := by
  refine ⟨Eventually.of_forall fun x _ => every_select (regions H f g p D
    (P := fun m => Flow.Interior m x) (fun u s => interior u p s D x)) x,?_,?_,?_⟩
  · exact ⟨trivial,trivial,Eventually.of_forall fun y _ => wave_contacts f p D y⟩
  · exact ⟨trivial,trivial,Eventually.of_forall fun y _ => wave_contacts g p D y⟩
  exact Eventually.of_forall fun y _ => wall_contacts H f g p D y

theorem smooth : Flow.SmoothFlux (mesh H f g p D) :=
  fun i q => regions H f g p D (fun u s => region_smooth u p s D i q)

theorem distribution : Flow.Distribution (mesh H f g p D) (loads p D) univ :=
  Flow.distributional (smooth H f g p D) (law H f g p D)

theorem conserved (q : Flow.Qty)
    (hq : q = .mass ∨ (∃ j, q = .impulse j) ∨ q = .energy)
    {φ : Scalar} (hφ : Test φ) :
    (∫ x, Wedge.work φ (readout (mesh H f g p D) (Flow.summed q)) x) = 0 := by
  have h := Flow.conservative_sum (smooth H f g p D) (law H f g p D) q hq φ hφ (subset_univ _)
  have e : Flow.combined (loads p D) q = 0 := by
    funext a
    apply Finset.sum_eq_zero
    intro i _
    by_cases hslot : a.g.n = 1 <;> rcases hq with rfl|⟨j,rfl⟩|rfl <;>
      simp [Flow.rhs,Flow.rightHand,loads,Flow.physical,Flow.silent,hslot]
  rwa [e,surface_zero,add_zero] at h

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.wave_load
#print axioms Kasumi.Impact.Atlas.Curved.wall_load
#print axioms Kasumi.Impact.Atlas.Curved.wave_contacts
#print axioms Kasumi.Impact.Atlas.Curved.adjacent_wave
#print axioms Kasumi.Impact.Atlas.Curved.wall_contacts
#print axioms Kasumi.Impact.Atlas.Curved.regions
#print axioms Kasumi.Impact.Atlas.Curved.law
#print axioms Kasumi.Impact.Atlas.Curved.smooth
#print axioms Kasumi.Impact.Atlas.Curved.distribution
#print axioms Kasumi.Impact.Atlas.Curved.conserved
