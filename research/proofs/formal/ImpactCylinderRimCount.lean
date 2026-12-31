import ImpactCylinderRimAudit

/-! A sharp count for frames when the instrument reports energy only.
Equality of entire test functionals is an idealized, exact observation. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open scoped Classical

def allZero : {n : ℕ} → (Fin n → Vec) → Audit Bool n
  | 0,_ => .finish true
  | n+1,V => .ask (V 0) fun o =>
    if o = 0 then allZero (fun i : Fin n => V i.succ) else .finish false

theorem zero_test {n : ℕ} (F : Vec → Observation) (V : Fin n → Vec) :
    perform F (allZero V) = true ↔ ∀ i, F (V i) = 0 := by
  induction n with
  | zero => simp [allZero,perform]
  | succ n ih =>
    rw [allZero,perform]
    split
    · rename_i h
      rw [ih,Fin.forall_fin_succ]
      simp [h]
    rename_i h
    rw [perform,Fin.forall_fin_succ]
    simp [h]

def examines {I β : Type} [Fintype I] [Fintype β] (p : Flow.Mesh I)
    (W : β → Surface.Layer (Flow.State I)) (v : Vec) : Observation :=
  fun ψ => energyOnly p W ψ.1 v

theorem sufficient {I β : Type} [Fintype I] [Fintype β] (p : Flow.Mesh I)
    (W : β → Surface.Layer (Flow.State I)) (hp : Boost.Spatial p) (hc : Flow.SmoothFlux p)
    {a : ℝ} (ha : a ≠ 0) :
    perform (examines p W) (allZero (tetra a)) = true ↔ Conserves p W univ := by
  rw [zero_test,five_frames_iff ha hp hc]
  constructor
  · exact fun h ψ ht _ j => congrFun (h j) ⟨ψ,ht⟩
  exact fun h j => funext fun ψ => h _ ψ.2 (subset_univ _) j

def pad (k : ℕ) {n : ℕ} (s : Audit Bool n) : Audit Bool (n+k) :=
  match k with
  | 0 => s
  | j+1 => .ask 0 fun _ => pad j s

theorem perform_pad (k : ℕ) {n : ℕ} (s : Audit Bool n) (F : Vec → Observation) :
    perform F (pad k s) = perform F s := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem frame_count (n : ℕ) :
    (∃ s : Audit Bool n, ∀ (I β : Type) [Fintype I] [Fintype β] (p : Flow.Mesh I)
      (W : β → Surface.Layer (Flow.State I)), Boost.Spatial p → Flow.SmoothFlux p →
      (perform (examines p W) s = true ↔ Conserves p W univ)) ↔ 5 ≤ n := by
  constructor
  · rintro ⟨s,h⟩
    by_contra! hn
    exact insufficient hn s (fun l r =>
      h _ _ _ _ (trial_regular l r).1 (trial_regular l r).2.1)
  intro hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨pad k (allZero (tetra 1)),fun I β _ _ p W hp hc => ?_⟩
  rw [perform_pad,sufficient p W hp hc one_ne_zero]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.zero_test
#print axioms Kasumi.Impact.Atlas.Cylinder.sufficient
#print axioms Kasumi.Impact.Atlas.Cylinder.perform_pad
#print axioms Kasumi.Impact.Atlas.Cylinder.frame_count
