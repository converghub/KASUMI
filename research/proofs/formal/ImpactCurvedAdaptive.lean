import ImpactCurvedBlind

/-! An adaptive observation tree may choose each exact point and integral
probe after seeing all previous answers. A run can terminate at a different
depth for each set of data. Only its realized finite path will be frozen. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine
open scoped Classical

structure Report where
  left : ℝ
  right : ℝ
  observed : ℝ
  work : ℝ
  heat : Fin 5 → ℝ

inductive Strategy (α : Type) where
  | stop (result : α)
  | ask (y : ℝ) (φ : Scalar) (valid : Test φ) (next : Report → Strategy α)

variable (H : Sheet) (f g : Profile) (p : Params) (D : ℝ) {α : Type}

def report (y : ℝ) (φ : Scalar) : Report :=
  ⟨f.u y,g.u y,Flow.observed (mesh H f g p D) φ,Flow.work (mesh H f g p D) (loads p D) φ,
    Flow.heats (mesh H f g p D) (loads p D) φ⟩

def run : Strategy α → α
  | .stop r => r
  | .ask y φ _ next => run (next (report H f g p D y φ))

theorem path (T : Strategy α) :
    ∃ (S : Finset ℝ) (P : Finset Scalar), (∀ φ ∈ P, Test φ) ∧
      ∀ (u v : Profile), (∀ y ∈ S, u.u y = f.u y ∧ v.u y = g.u y) →
        (∀ φ ∈ P, identical H f g p D u v φ) → run H u v p D T = run H f g p D T := by
  induction T with
  | stop r => exact ⟨∅,∅,by simp,fun _ _ _ _ => rfl⟩
  | ask y φ valid next ih =>
    obtain ⟨S,P,hP,h⟩ := ih (report H f g p D y φ)
    refine ⟨insert y S,insert φ P,?_,fun u v hs hp => ?_⟩
    · intro ψ hψ
      rcases Finset.mem_insert.mp hψ with rfl|he
      · exact valid
      exact hP ψ he
    obtain ⟨hl,hr⟩ := hs _ (Finset.mem_insert_self _ _)
    obtain ⟨ho,hw,hh⟩ := hp _ (Finset.mem_insert_self _ _)
    have hrep : report H u v p D y φ = report H f g p D y φ := by
      rw [report,report,hl,hr,ho,hw,hh]
    rw [run,run,hrep]
    exact h u v (fun a ha => hs _ (Finset.mem_insert_of_mem ha))
      (fun a ha => hp _ (Finset.mem_insert_of_mem ha))

theorem adaptive_blind (T : Strategy α) (z ωL ωR ε : ℝ) (he : 0 < ε) :
    ∃ u v : Profile,
      run H u v p D T = run H f g p D T ∧ closeImage H f g p u v ε ∧
      (∀ s, sheetJump H u v p D s z = sheetJump H f g p D s z) ∧
      ∀ t, Crossing.curlZ (Crossing.branch u p (up p) D) (crossing H D t z) = ωL ∧
        Crossing.curlZ (Crossing.branch v p (up p) D) (crossing H D t z) = ωR := by
  obtain ⟨S,P,hP,h⟩ := path H f g p D T
  obtain ⟨u,v,hi,hs,_,_,hc,hj,hω⟩ := finite_blind H f g p D S (fun a : ↥P => a.val)
    (fun a => hP _ a.property) z ωL ωR ε he
  exact ⟨u,v,h u v (fun a ha => hs _ (Finset.mem_insert_of_mem ha))
    (fun a ha => hi ⟨a,ha⟩),hc,hj,hω⟩

theorem unbounded_error (T : Strategy ℝ) (z B ε : ℝ) (he : 0 < ε) :
    ∃ u v : Profile, run H u v p D T = run H f g p D T ∧ closeImage H f g p u v ε ∧
      ∀ t, B < |run H u v p D T -
        Crossing.curlZ (Crossing.branch u p (up p) D) (crossing H D t z)| := by
  obtain ⟨u,v,hr,hc,_,hω⟩ := adaptive_blind H f g p D T z (run H f g p D T - (B+1)) 0 ε he
  refine ⟨u,v,hr,hc,fun t => ?_⟩
  rw [hr,(hω t).1,sub_sub_cancel]
  exact lt_of_lt_of_le (lt_add_one B) (le_abs_self _)

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.path
#print axioms Kasumi.Impact.Atlas.Curved.adaptive_blind
#print axioms Kasumi.Impact.Atlas.Curved.unbounded_error
