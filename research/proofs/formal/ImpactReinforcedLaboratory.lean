import ImpactReinforcedMoving

/-! Calibrate one material against every translated observation and
every member of a fixed drive family. Adaptive constitutive queries
are evaluated on the resulting material. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig)
open Crossing (Profile)

abbrev Laboratory (r : Rig) :=
  Bank r × ({q // Family r q} → Profile → Rim.Arc → Vec → Measurements Bool)

def laboratory (r : Rig) (S : Material) : Laboratory r :=
  (bank r S,fun q f c v => readingsIn q.1 f c v S)

variable {α : Type} {r : Rig} {S : Material} {w : ℝ}

theorem laboratory_eq (h : Twin r w S) :
    laboratory r S = laboratory r (baseline r) := by
  refine Prod.ext (bank_eq h) ?_
  funext q f c v
  exact (same_frame f c v (same_family h q.2)).trans
    (same_frame f c v (same_family (base_twin r) q.2)).symm

def report (r : Rig) (plan : Laboratory r → Survey α) (S : Material) :=
  run r S (plan (laboratory r S))

theorem calibrated_survey (plan : Laboratory r → Survey α) {ε : ℝ}
    (hw : weight r ≤ w) (hε : 0 < ε) :
    ∃ S, Twin r w S ∧ Close S (baseline r) ε ∧
      laboratory r S = laboratory r (baseline r) ∧
      report r plan S = report r plan (baseline r) := by
  rcases hw.eq_or_lt with he|he
  · subst w
    refine ⟨baseline r,base_twin r,fun X => ?_,rfl,rfl⟩
    simpa only [sub_self,abs_zero,norm_zero,add_zero] using hε
  let p := plan (laboratory r (baseline r))
  obtain ⟨A,ha,hc,_,ht⟩ := blind r (fun _ => p) he hε
  refine ⟨A,ha,hc,laboratory_eq ha,?_⟩
  rw [report,report,laboratory_eq ha]
  exact ht

def Transverse (b : Body) (x : X) (v : ℝ) :=
  b.solid = true ∧ stiffness b x = v ∧ ∀ (ρ₀ : ℝ) (u : Interface.Caloric) (s : ℝ),
    secondVariation b x ρ₀ u s polarization direction 0 = v

theorem moving_response (h : Twin r w S) (f : Profile) (c : Rim.Arc) (v : Vec)
    {x : X} (hx : Boost.pull v x ∈ Rim.domain r c) (hy : 1 < Boost.pull v x 2) (i : Bool) :
    Transverse ((select (translated r f c v S) x).phase i) x (2*w*r.d.k) := by
  have hp : Boost.Spatial (experiment r f c S) := (spatial _ _).mpr (spatial_rim _ _ _)
  rw [translated,Boost.select_mesh v hp]
  change Transverse (Boost.body v ((select (experiment r f c S) (Boost.pull v x)).phase i))
    x (2*w*r.d.k)
  rw [experiment_select f c _ _ _ hy]
  refine ⟨rfl,twin_stiffness h hx.1 hy.le (sideIndex r (Boost.pull v x)) i,fun ρ₀ u s => ?_⟩
  exact (twin_response h hx.1 hy.le (sideIndex r (Boost.pull v x)) i ρ₀ u s
    polarization direction 0).trans (stiffness_thermal w r (sideIndex r (Boost.pull v x)) i (Boost.pull v x) ρ₀ u s)

theorem simultaneous (plan : Laboratory r → Survey α) {ε L : ℝ} (hε : 0 < ε)
    (hL : minimumResponse r ≤ L) :
    ∃ w S, Twin r w S ∧ Close S (baseline r) ε ∧
      laboratory r S = laboratory r (baseline r) ∧
      report r plan S = report r plan (baseline r) ∧
      ∀ q, Family r q → ∀ f c, Realized q f c w S ∧
        ∀ v x, Boost.pull v x ∈ Rim.domain q c → 1 < Boost.pull v x 2 → ∀ i,
          Transverse ((select (translated q f c v S) x).phase i) x L := by
  let w := L / (2*r.d.k)
  have hk := mul_pos zero_lt_two r.d.stiffness
  have hw : weight r ≤ w := by
    apply (le_div_iff₀ hk).mpr
    unfold minimumResponse at hL
    linarith only [hL]
  have he : 2*w*r.d.k = L := by
    rw [mul_comm 2,mul_assoc]
    exact div_mul_cancel₀ _ hk.ne'
  obtain ⟨A,ha,hc,hl,ht⟩ := calibrated_survey plan hw hε
  refine ⟨w,A,ha,hc,hl,ht,fun q hq f c => ⟨realized (same_family ha hq) f c,?_⟩⟩
  intro v x hx hy i
  have hv := moving_response (same_family ha hq) f c v hx hy i
  rwa [hq.1,he] at hv

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.laboratory_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.calibrated_survey
#print axioms Kasumi.Impact.Atlas.Reinforced.moving_response
#print axioms Kasumi.Impact.Atlas.Reinforced.simultaneous
