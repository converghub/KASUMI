import ImpactObservation

/-! Convert the local minimax theorem into one for total heat over the
experiment. A policy may inspect the full masked field before deciding
which pressure probe to query. -/
noncomputable section
namespace Kasumi.Impact
open Coupled Shot

variable {I : Type} {o : Shot} {B : Bench o}

def adjust (f : ℝ → ℝ) : Policy I → Policy I
  | .report x => .report (f x)
  | .measure i next => .measure i (fun k => adjust f (next k))

theorem adjustment (p : I → o.Probe) (a : Fluid) (D : Policy I) (f : ℝ → ℝ) (y : ℝ) :
    Outputs p a y (adjust f D) ↔ ∃ x, Outputs p a x D ∧ y = f x := by
  induction D with
  | report x => simp [adjust,Outputs]
  | measure i next ih =>
    simp only [adjust,Outputs,ih]
    constructor
    · rintro ⟨k,hk,u,hu,h⟩
      exact ⟨u,⟨k,hk,hu⟩,h⟩
    rintro ⟨u,⟨k,hk,hu⟩,h⟩
    exact ⟨k,hk,u,hu,h⟩

def recoverable (E : Study B) (p : I → o.Probe) (e : ℝ) :=
  ∃ decide : (X → Body) → Policy I, ∀ a, ∀ h : Fits o a, ∀ u,
    Outputs p a u (decide (E.observe h)) → |u-(E.run h).events| ≤ e

variable (E : Study B) (p : I → o.Probe) (e : ℝ)

theorem attainable_local :
    recoverable E p e ↔ ∃ D, Guarantees p D (e/(-E.start)) := by
  have hpos := neg_pos.mpr E.early
  constructor
  · rintro ⟨D,hD⟩
    obtain ⟨x,hx⟩ := o.exists_exponent
    refine ⟨adjust (fun u => (u-E.tail)/(-E.start)) (D (E.observe (fits hx))),?_⟩
    intro a ha y hy
    obtain ⟨u,hu,rfl⟩ := (adjustment _ _ _ _ _).mp hy
    rw [E.observation (fits hx) ha] at hu
    have hm := hD a ha u hu
    rw [E.events] at hm
    rw [le_div_iff₀ hpos,←abs_of_pos hpos,←abs_mul,abs_of_pos hpos,
      sub_mul,div_mul_cancel₀ _ hpos.ne']
    convert hm using 2
    ring
  rintro ⟨D,hD⟩
  refine ⟨fun _ => adjust (fun u => -E.start*u+E.tail) D,fun a ha y hy => ?_⟩
  obtain ⟨u,hu,rfl⟩ := (adjustment _ _ _ _ _).mp hy
  rw [E.events,add_sub_add_right_eq_sub,←mul_sub,abs_mul,abs_of_pos hpos,mul_comm]
  exact (le_div_iff₀ hpos).mp (hD a ha u hu)

theorem total_recovery :
    recoverable E p e ↔
      (-E.start) * o.radius ≤ e ∨ ∃ i, (-E.start) * o.risk (p i) ≤ e := by
  rw [attainable_local,attainable]
  simp only [le_div_iff₀ (neg_pos.mpr E.early),mul_comm _ (-E.start)]

theorem total_exact :
    recoverable E p 0 ↔ ∃ i, (p i).error = 0 := by
  rw [attainable_local,zero_div,exact_iff]

theorem total_minimax (i : I) (h : ∀ j, o.noise (p i) ≤ o.noise (p j)) :
    IsLeast {r | recoverable E p r} ((-E.start) * o.risk (p i)) := by
  refine ⟨(total_recovery E p _).mpr (Or.inr ⟨i,le_rfl⟩),fun r hr => ?_⟩
  rw [mul_comm,←le_div_iff₀ (neg_pos.mpr E.early)]
  exact (policy_minimax p i h).2 ((attainable_local E p r).mp hr)

theorem without_probes :
    IsLeast {r | ∃ estimate : (X → Body) → ℝ,
        ∀ a, ∀ h : Fits o a, |estimate (E.observe h) - (E.run h).events| ≤ r}
      ((-E.start) * o.radius) := by
  let none : Empty → o.Probe := Empty.elim
  constructor
  · refine ⟨fun _ => -E.start*o.center + E.tail,fun a h => ?_⟩
    rw [E.events,add_sub_add_right_eq_sub,←mul_sub,abs_mul,abs_of_pos (neg_pos.mpr E.early)]
    exact mul_le_mul_of_nonneg_left (o.minimax.1 a h) (neg_pos.mpr E.early).le
  rintro r ⟨F,hF⟩
  have hr : recoverable E none r := by
    refine ⟨fun y => .report (F y),fun a h v hv => ?_⟩
    change v = F (E.observe h) at hv
    rw [hv]
    exact hF a h
  rcases (total_recovery E none r).mp hr with h|⟨i,_⟩
  · exact h
  exact i.elim

end Kasumi.Impact
#print axioms Kasumi.Impact.adjustment
#print axioms Kasumi.Impact.attainable_local
#print axioms Kasumi.Impact.total_recovery
#print axioms Kasumi.Impact.total_exact
#print axioms Kasumi.Impact.total_minimax
#print axioms Kasumi.Impact.without_probes
