import ImpactArcObserverExtend

/-! Classifying a continuation at the law actually inspected, which may differ from the experiment's original baseline. -/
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

variable {I : Type} [Fintype I] {E : Experiment I}

def inspections (F : Plane → ℝ) : Protocol E → List Plane
  | .stop => []
  | .measure s n => inspections F (n (display s F))
  | .inspect x n => x :: inspections F (n F)

def panels (F : Plane → ℝ) : Protocol E → List (Gauge E)
  | .stop => []
  | .measure s n => s :: panels F (n (display s F))
  | .inspect _ n => panels F (n F)

theorem route (P : Protocol E) (F G : Plane → ℝ) :
    logbook P G = logbook P F ↔
      (∀ s ∈ panels F P, display s G = display s F) ∧
      Envelope.Fits F G (sites (inspections F P)) := by
  change _ ↔ _ ∧ ∀ x ∈ inspections F P, G =ᶠ[𝓝 x] F
  induction P with
  | stop => simp [logbook,panels,inspections]
  | measure s n ih =>
    rw [logbook,logbook,List.cons.injEq,Sum.inl.injEq,panels,inspections]
    by_cases he : display s G = display s F
    · rw [he,ih]
      simp [he]
    simp [he]
  | inspect x n ih =>
    rw [logbook,logbook,List.cons.injEq,Sum.inr.injEq,Sigma.mk.injEq,heq_eq_eq,panels,inspections]
    by_cases he : (G : GermAt x) = F
    · rw [he,ih]
      simp [Filter.Germ.coe_eq.mp he]
    simp [Filter.Germ.coe_eq.not.mp he]

theorem sample_route (F : Plane → ℝ) (xs : List Plane) :
    inspections F (sample E xs) = xs ∧ panels F (sample E xs) = [] := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => simp [sample,panels,inspections,ih]

theorem extend_route (P Q : Protocol E) (F : Plane → ℝ) :
    inspections F (extend Q P) = inspections F P ++ inspections F Q ∧
    panels F (extend Q P) = panels F P ++ panels F Q := by
  induction P with
  | stop => exact ⟨rfl,rfl⟩
  | measure s n ih =>
    simp [extend,panels,inspections,(ih (display s F)).1,(ih (display s F)).2]
  | inspect x n ih =>
    simp [extend,panels,inspections,(ih F).1,(ih F).2]

theorem same_route (P : Protocol E) (F : Plane → ℝ) (h : logbook P F = logbook P E.F) :
    inspections F P = probes P ∧ panels F P = windows P := by
  induction P with
  | stop => exact ⟨rfl,rfl⟩
  | measure s n ih =>
    rw [logbook,logbook,List.cons.injEq,Sum.inl.injEq] at h
    obtain ⟨he,hn⟩ := h
    rw [he] at hn
    obtain ⟨h₁,h₂⟩ := ih _ hn
    simp [inspections,panels,probes,windows,he,h₁,h₂]
  | inspect x n ih =>
    rw [logbook,logbook,List.cons.injEq,Sum.inr.injEq,Sigma.mk.injEq,heq_eq_eq] at h
    obtain ⟨⟨_,he⟩,hn⟩ := h
    rw [he] at hn
    obtain ⟨h₁,h₂⟩ := ih _ hn
    simp [inspections,panels,probes,windows,he,h₁,h₂]

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.route
#print axioms Kasumi.Impact.Atlas.ArcObserver.sample_route
#print axioms Kasumi.Impact.Atlas.ArcObserver.extend_route
#print axioms Kasumi.Impact.Atlas.ArcObserver.same_route
