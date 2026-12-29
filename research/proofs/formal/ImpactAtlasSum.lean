import ImpactAtlasConservation

/-! Summation over the same phases on each side keeps the pair exchange
internal. Capillary impulse and surface power remain explicit. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Flow
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

variable {I : Type} [Fintype I]

def summed (q : Qty) (m : State I) : Current :=
  fun k x => ∑ i, flux i q m k x

def combined (J : Loads I) (q : Qty) (e : Face I) :=
  ∑ i, rhs J i q e

def smooth_all (m : State I) := ∀ i q k, ContDiff ℝ 1 (flux i q m k)

variable {p : Mesh I} {J : Loads I} {A : Set X}

theorem every_all {α ι : Type} {P : ι → α → Prop} {t : Patch α}
    (h : ∀ i, Every (P i) t) : Every (fun a => ∀ i, P i a) t := by
  induction t with
  | leaf => exact h
  | split g l r hl hr =>
    simp only [Every] at h ⊢
    exact ⟨hl fun i => (h i).1,hr fun i => (h i).2⟩

theorem summed_smooth (h : SmoothFlux p) (q : Qty) : Smooth p (summed q) := by
  have he : Every smooth_all p := every_all fun i => every_all fun k => h i k
  refine every_mono he fun m hm k => ?_
  exact ContDiff.sum (s := Finset.univ) fun i _ => hm i q k

theorem summed_density (q : Qty) {m : State I} {x : X} (h : Interior m x) :
    density (summed q) m x = ∑ i, source i q m x := by
  have hd (i : I) (k : Slot) : DifferentiableAt ℝ (flux i q m k) x := by
    have hi := h.1.eqs i
    unfold flux
    cases q with
    | mass => exact hi.m k
    | impulse j => exact hi.p j k
    | energy => exact hi.e k
    | caloric => exact hi.u k
    | column j =>
      rw [row,solidOnly]
      split
      · exact Piola.column_diff hi.toRegular j k
      exact differentiableAt_const _
    | strain a j =>
      rw [row,solidOnly]
      split
      · exact Piola.evolution_diff hi.toRegular a j k
      exact differentiableAt_const _
  have hd' (k : Slot) : dx k (summed q m k) x = ∑ i, dx k (flux i q m k) x :=
    dx_sum _ (fun i => hd i k) _
  simp only [density,divergence,hd']
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => local_rate h i q

theorem summed_jump (q : Qty) (e : Face I) :
    jump (summed q) e = ∑ i, jump (flux i q) e := by
  simp only [jump,normal,Wedge.work,summed,Finset.sum_mul,Finset.sum_sub_distrib]
  congr 1 <;> rw [Finset.sum_comm]

theorem combined_jump (q : Qty) {e : Face I} (h : Contacts J e) :
    jump (summed q) e = combined J q e := by
  rw [summed_jump]
  exact Finset.sum_congr rfl fun i _ => (matching_iff h.1 J).mpr (matching h) i q

theorem conservative {m : State I} {x : X} (h : Interior m x) :
    (∀ a, density (summed (.impulse a)) m x = 0) ∧
    density (summed .energy) m x = 0 ∧ density (summed .mass) m x = 0 := by
  have hd (q : Qty) : density (summed q) m x = ∑ i, density (flux i q) m x := by
    rw [summed_density q h]
    exact Finset.sum_congr rfl fun i _ => (local_rate h i q).symm
  refine ⟨fun a => (hd _).trans ((cancellation h.1).1 a),
    (hd _).trans (cancellation h.1).2,?_⟩
  rw [hd]
  exact Finset.sum_eq_zero fun i _ => (h.1.eqs i).continuity

theorem conservative_sum (hc : SmoothFlux p) (h : CoupledLaw p J A)
    (q : Qty) (hq : q = .mass ∨ (∃ j, q = .impulse j) ∨ q = .energy) :
    WeakOn A (readout p (summed q)) (surface p (combined J q)) := by
  intro φ ht hs
  refine assemble (summed_smooth hc q) (V := 0) (F := combined J q) (A := A)
    ⟨?_,edges_mono h.2 (fun _ he => combined_jump q he)⟩ ht ((subset_tsupport _).trans hs)
  filter_upwards [h.1] with x hx ha
  obtain ⟨hm,he,hu⟩ := conservative (hx ha)
  rcases hq with rfl|⟨j,rfl⟩|rfl
  · exact hu
  · exact hm j
  exact he

theorem mass_sum (hc : SmoothFlux p) (h : CoupledLaw p J A)
    {φ : Scalar} (hp : Test φ) (hs : tsupport φ ⊆ A) :
    (∫ x, Wedge.work φ (readout p (summed .mass)) x) = 0 := by
  have he := conservative_sum hc h .mass (.inl rfl) φ hp hs
  have h₀ : combined J .mass = 0 := by funext e; simp [combined,rhs,rightHand]
  rwa [h₀,surface_zero,add_zero] at he

end Kasumi.Impact.Atlas.Flow
#print axioms Kasumi.Impact.Atlas.Flow.every_all
#print axioms Kasumi.Impact.Atlas.Flow.summed_smooth
#print axioms Kasumi.Impact.Atlas.Flow.summed_density
#print axioms Kasumi.Impact.Atlas.Flow.summed_jump
#print axioms Kasumi.Impact.Atlas.Flow.combined_jump
#print axioms Kasumi.Impact.Atlas.Flow.conservative
#print axioms Kasumi.Impact.Atlas.Flow.conservative_sum
#print axioms Kasumi.Impact.Atlas.Flow.mass_sum
