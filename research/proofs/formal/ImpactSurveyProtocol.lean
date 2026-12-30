import ImpactSurveyData

/-! One legal case. The trial, signed balance and ideal decoding are unconditional. The error bounds require a contract on individual observations, with no independence assumption. -/
noncomputable section
namespace Kasumi.Impact.Port.SurveyApp
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas Atlas.Cylinder
open Rail.AppMaterial (Inputs Legal rig vessel)
open TrackingLens (amount amount_pos duration_pos duration_le signal app_response rate rate_mem)
open Design (Grid Channel)

variable {z : Inputs} (e : Legal z) {q p r t : ℝ} {m n j : ℕ}


open LensExact (broadRows)

def curveOf (T : ℝ) (y : Heat) (d : Grid) :=
  lift (meshStep T d.n) d.m d.n d.j (Optics.recoverHeat (Optics.castRows broadRows) 3 y)

theorem width_pos : (0:ℝ) < 3 := by norm_num

def Ideal (e : Legal z) (q : ℝ) : Prop :=
  TrackingLens.Result e q ∧
  (∀ d, Consistent (book e q d) ∧
    (∑ i, book e q d i) = Balance.reading (series e d) d.n (Rail.AppMaterial.read e q) ∧
    output e d = forwardIncrements z.duration (kinetic e) (load e) z.nu z.stiffness d ∧
    output e d = sumError (book e q d)) ∧
  curveOf z.duration (scans e q width_pos) = book e q ∧
  Design.result z.duration 3 (readings e q width_pos) = book e q ∧
  ∀ d : Grid, 0 < d.j →
    infer (meshStep z.duration d.n) d.n d.j (outputs e d) = triple (book e q d)

theorem ideal (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) : Ideal e q := by
  refine ⟨TrackingLens.app_result e hq, fun d =>
    ⟨signs e hq d,sums e hq d,closed_output e d,actual e hq d⟩,?_,
    combined e hq width_pos,three_exact e hq⟩
  funext d
  rw [curveOf,thermal e hq,as_eight e hq]

def Plan (z : Inputs) (c : File) : Prop :=
  (∀ i, (c.thermal i).T = z.duration) ∧ (∀ i, (c.mixed i).T = z.duration) ∧
  (∀ i, (c.stops i).T = z.duration) ∧
  (∀ i, (c.thermal i).place = none) ∧
  (fun i => (c.mixed i).place) = location ∘ Design.plan z.duration ∧
  (fun i => (c.stops i).place) = probes c.target ∧ 0 < c.target.j ∧
  (c.retained = true ↔ eps (meshStep z.duration c.target.n) c.target.j ≤ 1/2)

def Guarantee (e : Legal z) (q : ℝ) (c : File) : Prop :=
  let d := c.target
  let h := meshStep z.duration d.n
  (Faithful c.thermal (scans e q width_pos) → ∀ g i,
    |curveOf z.duration (mid c.thermal) g i-book e q g i| ≤ c.thermalLimit) ∧
  (Faithful c.mixed (readings e q width_pos) → ∀ g i,
    |Design.result z.duration 3 (mid c.mixed) g i-book e q g i| ≤ c.mixedLimit) ∧
  (Faithful c.stops (outputs e d) → ∀ i,
    let δ := |infer h d.n d.j (mid c.stops) i-triple (book e q d) i|
    δ ≤ cost (rows h d.n d.j i) (err c.stops) ∧
    (c.retained = true → δ ≤ worst*(c.stopError:ℝ)))

variable {c : File}

theorem plan_check (hc : check z c = true) : Plan z c := by
  simp only [check,stageOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨ht,hm⟩,hs⟩,_⟩,hj⟩,he⟩ := hc
  obtain ⟨t,t'⟩ := ticket_tags ht
  obtain ⟨m,m'⟩ := ticket_tags hm
  obtain ⟨s,s'⟩ := ticket_tags hs
  exact ⟨t,m,s,congrFun t',m'.trans (scheduled _).symm,s',hj,
    he.trans (half_iff _ _).symm⟩

theorem guarantee (hq : q ∈ Ioo 0 (Rail.Stability.cap (rig e))) (hc : check z c = true) :
    Guarantee e q c := by
  have he := (plan_check hc).2.2.2.2.2.2.2
  simp only [check,stageOK,budgetOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨ht,hm⟩,hs⟩,hf,hr,_,_,h₁,h₂⟩,hj⟩,_⟩ := hc
  constructor
  · intro h d i
    refine (thermal_bound e hq (ticket_bounds ht h) d i).trans ?_
    simpa using (Rat.cast_le (K:=ℝ)).mpr h₁
  constructor
  · intro h d i
    have ha := ticket_bounds hm h
    simp only [prices c z.duration] at ha
    refine (combined_bound e hq width_pos (Rat.cast_nonneg.mpr hf)
      (Rat.cast_nonneg.mpr hr) ha d i).trans ?_
    simpa [Design.ceiling] using (Rat.cast_le (K:=ℝ)).mpr h₂
  intro h i
  refine ⟨stopped_bound e hq _ hj h i,fun hr => ?_⟩
  rw [←three_exact e hq _ hj]
  exact noise (div_pos (duration_pos e) (Nat.cast_pos.mpr c.target.steps))
    c.target.steps hj (he.mp hr) (ticket_bounds hs h) i

def Certification (e : Legal z) (c : File) : Prop :=
  Plan z c ∧ Ideal e (rate e) ∧ Guarantee e (rate e) c ∧
  ∀ q ∈ Ioo 0 (Rail.Stability.cap (rig e)), Ideal e q ∧ Guarantee e q c

theorem certify (hc : check z c = true) : Certification e c :=
  ⟨plan_check hc,ideal e (rate_mem e),guarantee e (rate_mem e) hc,
    fun _ hq => ⟨ideal e hq,guarantee e hq hc⟩⟩

end Kasumi.Impact.Port.SurveyApp
#print axioms Kasumi.Impact.Port.SurveyApp.width_pos
#print axioms Kasumi.Impact.Port.SurveyApp.ideal
#print axioms Kasumi.Impact.Port.SurveyApp.plan_check
#print axioms Kasumi.Impact.Port.SurveyApp.guarantee
#print axioms Kasumi.Impact.Port.SurveyApp.certify
