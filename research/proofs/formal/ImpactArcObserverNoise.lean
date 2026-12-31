import ImpactArcObserverOptimal
import ImpactPopulationNoise

/-! Recorded adaptive measurements with arbitrary independent bounded scalar errors. The observed trajectory and its stopping time may themselves depend on all earlier errors. Germ inspections remain exact. -/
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
abbrev Stream := ℕ → ℝ
abbrev Report (E : Experiment I) := Gauge E × ℝ

def bounded (ε : ℝ) (e : Stream) := ∀ i, |e i| ≤ ε
def tail (e : Stream) : Stream := fun i => e (i+1)

def reports : Protocol E → (Plane → ℝ) → Stream → List (Report E)
  | .stop, _, _ => []
  | .measure s n, F, e =>
    let d := display s F + e 0
    (s,d) :: reports (n d) F (tail e)
  | .inspect _ n, F, e => reports (n F) F e

def locations : Protocol E → (Plane → ℝ) → Stream → List Plane
  | .stop, _, _ => []
  | .measure s n, F, e => locations (n (display s F + e 0)) F (tail e)
  | .inspect x n, F, e => x :: locations (n F) F e

theorem observed_data (P : Protocol E) {F G : Plane → ℝ} {e d : Stream}
    (he : noisy P G d = noisy P F e) :
    reports P G d = reports P F e ∧ locations P G d = locations P F e := by
  induction P generalizing e d with
  | stop => exact ⟨rfl,rfl⟩
  | measure s n ih =>
    rw [noisy,noisy,List.cons.injEq,Sum.inl.injEq] at he
    obtain ⟨h,ht⟩ := he
    rw [h] at ht
    obtain ⟨h₁,h₂⟩ := ih _ (d := tail d) (e := tail e) ht
    simp only [reports,locations,h,h₁,h₂,and_self]
  | inspect x n ih =>
    rw [noisy,noisy,List.cons.injEq,Sum.inr.injEq,Sigma.mk.injEq,heq_eq_eq] at he
    obtain ⟨⟨_,h⟩,ht⟩ := he
    rw [h] at ht
    obtain ⟨h₁,h₂⟩ := ih _ ht
    simp only [reports,locations,h,h₁,h₂,and_self]

theorem replay (P : Protocol E) (F G : Plane → ℝ) (e : Stream) {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ d, bounded ε d ∧ noisy P G d = noisy P F e) ↔
      (∀ z ∈ reports P F e, |display z.1 G - z.2| ≤ ε) ∧
      ∀ x ∈ locations P F e, G =ᶠ[𝓝 x] F := by
  induction P generalizing e with
  | stop =>
    exact ⟨fun _ => by simp [reports,locations],fun _ => ⟨0,fun _ => by simpa,rfl⟩⟩
  | measure s n ih =>
    simp only [reports,locations,List.forall_mem_cons,noisy,List.cons.injEq,Sum.inl.injEq]
    let y := display s F + e 0
    constructor
    · rintro ⟨d,hd,he,ht⟩
      rw [he] at ht
      obtain ⟨hr,hp⟩ := (ih y (tail e)).mp ⟨tail d,fun k => hd (k+1),ht⟩
      refine ⟨⟨?_,hr⟩,hp⟩
      rw [←he,sub_add_cancel_left,abs_neg]
      exact hd 0
    rintro ⟨⟨hs,hr⟩,hp⟩
    obtain ⟨d,hd,ht⟩ := (ih y (tail e)).mpr ⟨hr,hp⟩
    let D : Stream := fun i => Nat.casesOn i (y - display s G) d
    have he : display s G + D 0 = y := add_sub_cancel _ _
    refine ⟨D,?_,he,?_⟩
    · intro i
      cases i with
      | zero => exact (abs_sub_comm _ _).trans_le hs
      | succ k => exact hd k
    rw [he]
    exact ht
  | inspect x n ih =>
    simp only [reports,locations,List.forall_mem_cons,noisy,List.cons.injEq,Sum.inr.injEq,
      Sigma.mk.injEq,heq_eq_eq,true_and]
    constructor
    · rintro ⟨d,hd,he,ht⟩
      rw [he] at ht
      obtain ⟨hr,hp⟩ := (ih F e).mp ⟨d,hd,ht⟩
      exact ⟨hr,Filter.Germ.coe_eq.mp he,hp⟩
    rintro ⟨hr,hx,hp⟩
    obtain ⟨d,hd,ht⟩ := (ih F e).mpr ⟨hr,hp⟩
    have he : (G : GermAt x) = F := Filter.Germ.coe_eq.mpr hx
    exact ⟨d,hd,he,by rw [he]; exact ht⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.observed_data
#print axioms Kasumi.Impact.Atlas.ArcObserver.replay
