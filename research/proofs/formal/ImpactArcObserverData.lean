import ImpactArcObserverJets

/-! An archived decision uses real numbers only. Each scalar report contributes an intercept, signed aperture and observed value. Each inspected thermodynamic point needs just its position, energy and first derivative. Ordered determinant test counts include the two fixed stations and both positivity rows. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

open Rail.Window (boundary)
open Reinforced (experiment)
variable (f : Profile) (c : Rim.Arc) (h : MaterialConditions r w S) (v : Models r)

open Envelope.Observation (moment residual_eval)
variable (P : Protocol (scene f c h v)) (s : Gauge (scene f c h v))

variable (e : Stream) {ε q : ℝ} {A B : Set Plane}
variable {Z Y : Set (Report (scene f c h v))}

structure Channel where
  offset : ℝ
  slope : ℝ
  observed : ℝ

def values (Y : Set (Report (scene f c h v))) (i : Y) : Channel :=
  ⟨intercept f c h v i.val.1,aperture f c h v i.val.1,i.val.2⟩

def tested {ι κ : Type} [Fintype ι] (r : Rig) (R : ι → Sample) (C : κ → Channel) (ε : ℝ) :=
  {q | permits (hidden r) R (invert r q) ∧
    ∀ j, |(C j).offset + (C j).slope * q - (C j).observed| ≤ ε}

theorem exact_test [Fintype A] (hs : A ⊆ positive) :
    compatibleRates f c h v ε A Z =
      tested r (jets v A) (values f c h v Z) ε := by
  ext t
  simp only [compatibleRates,tested,mem_setOf_eq,measured_rates v hs]
  exact and_congr_right (fun _ => ⟨fun hh i => hh _ i.property,fun hh z hz => hh ⟨z,hz⟩⟩)

def tests (A : Set Plane) [Fintype A] :=
  Fintype.card (Envelope.Price.Index ((Bool ⊕ A) ⊕ Bool))

theorem test_count [Fintype A] :
    tests A = (A.ncard + 4) + (A.ncard + 4)^2 + (A.ncard + 4)^3 := by
  rw [tests,Envelope.Price.test_count,Fintype.card_sum,Fintype.card_bool,
    ← Set.Nat.card_coe_set_eq A,Nat.card_eq_fintype_card]
  ring

theorem test_bound [Fintype A] (ha : A.ncard ≤ 4) : tests A ≤ 584 := by
  rw [test_count]
  have h₁ : A.ncard + 4 ≤ 8 := by omega
  exact (Nat.add_le_add (Nat.add_le_add h₁ (Nat.pow_le_pow_left h₁ 2))
    (Nat.pow_le_pow_left h₁ 3))

theorem finite_data (he : bounded ε e) (hs : scanned f c h v P e ⊆ positive) :
    ∃ T ⊆ scanned f c h v P e, ∃ Y ⊆ received f c h v P e,
      T.ncard + Y.ncard ≤ 4 ∧ Y.Finite ∧ archives f c h v P e ε T Y ∧
      ∃ _inst : Fintype T, tests T ≤ 584 ∧
        feasibleRates f c h v P e ε = tested r (jets v T) (values f c h v Y) ε := by
  obtain ⟨T,hT,Y,hY,h₄,hr⟩ := all_volumes f c h v P e he hs
  letI := ((scanned_finite f c h v P e).subset hT).fintype
  exact ⟨T,hT,Y,hY,h₄,(received_finite f c h v P e).subset hY,hr,inferInstance,
    test_bound (by omega),hr.1.trans (exact_test f c h v (hT.trans hs))⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.exact_test
#print axioms Kasumi.Impact.Atlas.ArcObserver.test_count
#print axioms Kasumi.Impact.Atlas.ArcObserver.test_bound
#print axioms Kasumi.Impact.Atlas.ArcObserver.finite_data
