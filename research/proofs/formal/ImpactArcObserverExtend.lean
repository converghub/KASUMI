import ImpactArcObserverSharp

/-! Append a full adaptive procedure or an ordered list of material inspections to an existing observation branch. Exact equality of transcripts splits into exact equality for the two procedures, even for data-dependent stopping times. -/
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

def extend (Q : Protocol E) : Protocol E → Protocol E
  | .stop => Q
  | .measure s n => .measure s (fun q => extend Q (n q))
  | .inspect x n => .inspect x (fun y => extend Q (n y))

def sample (E : Experiment I) : List Plane → Protocol E
  | [] => .stop
  | x :: xs => .inspect x (fun _ => sample E xs)

def sites (xs : List Plane) : Set Plane := {x | x ∈ xs}

theorem extend_log (P Q : Protocol E) (F G : Plane → ℝ) :
    logbook (extend Q P) G = logbook (extend Q P) F ↔
      logbook P G = logbook P F ∧ logbook Q G = logbook Q F := by
  induction P with
  | stop => simp [extend,logbook]
  | measure s n ih =>
    simp only [extend,logbook,List.cons.injEq,Sum.inl.injEq]
    by_cases he : display s G = display s F
    · simp only [he,ih,true_and]
    simp only [he,false_and]
  | inspect x n ih =>
    simp only [extend,logbook,List.cons.injEq,Sum.inr.injEq,Sigma.mk.injEq,heq_eq_eq,
      true_and]
    by_cases he : (G : GermAt x) = F
    · simp only [he,ih,true_and]
    simp only [he,false_and]

theorem sample_log (xs : List Plane) (F G : Plane → ℝ) :
    logbook (sample E xs) G = logbook (sample E xs) F ↔ Envelope.Fits F G (sites xs) := by
  induction xs with
  | nil => simp [sample,logbook,Envelope.Fits,sites]
  | cons x xs ih =>
    simp only [sample,logbook,List.cons.injEq,Sum.inr.injEq,Sigma.mk.injEq,heq_eq_eq,
      true_and,ih,Filter.Germ.coe_eq]
    constructor
    · rintro ⟨hx,hs⟩ y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact hx
      exact hs _ h
    exact fun h => ⟨h _ List.mem_cons_self,fun _ hy => h _ (List.mem_cons_of_mem _ hy)⟩

def quartet (p : Plane) (a : ℝ) :=
  [probeAt p a .A,probeAt p a .B,probeAt p a .C,probeAt p a .D]

theorem quartet_sites (p : Plane) (a : ℝ) : sites (quartet p a) = targets p a := by
  ext x
  simp [sites,quartet,targets,Four.probes,eq_comm]

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.extend_log
#print axioms Kasumi.Impact.Atlas.ArcObserver.sample_log
#print axioms Kasumi.Impact.Atlas.ArcObserver.quartet_sites
