import ImpactIndistinguishable

/-! Necessary and sufficient error targets from the full capture.
A procedure may choose both the next measurement and when to stop. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Shot

variable {o : Shot} {B : Bench o} {I : Type} (d : Setup) (E : Study B) (p : I → o.Probe)

def possible (e : ℝ) :=
  ∃ decide : Capture → Policy I, ∀ a, ∀ h : Fits o a, ∀ u,
    Outputs p a u (decide (record d (E.run h))) →
      |u-(Solution.ledger d (E.run h)).front| ≤ e

theorem attainable_front (e : ℝ) :
    possible d E p e ↔
      4*(-E.start) * o.radius ≤ e ∨ ∃ i, 4*(-E.start) * o.risk (p i) ≤ e := by
  have aux : possible d E p e ↔ recoverable E p (e/4) := by
    obtain ⟨x,hx⟩ := o.exists_exponent
    constructor
    · rintro ⟨D,hD⟩
      refine ⟨fun _ => adjust (fun v => v/4) (D (record d (E.run (fits hx)))),
        fun a ha y hy => ?_⟩
      obtain ⟨u,hu,rfl⟩ := (adjustment _ _ _ _ _).mp hy
      rw [same_capture d E (fits hx) ha] at hu
      have m := hD a ha u hu
      rw [show (Solution.ledger d (E.run ha)).front = 4 * (E.run ha).events from
        shock_identity d E ha] at m
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
      have r : |(u/4)-(E.run ha).events| * 4 = |u - 4*(E.run ha).events| := by
        rw [show |u/4 - (E.run ha).events| * 4 = |(u/4-(E.run ha).events) * 4|
          by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]]
        congr 1
        ring
      rwa [r]
    rintro ⟨D,hD⟩
    refine ⟨fun _ => adjust (fun v => 4*v) (D (E.observe (fits hx))),
      fun a ha y hy => ?_⟩
    obtain ⟨u,hu,rfl⟩ := (adjustment _ _ _ _ _).mp hy
    rw [E.observation (fits hx) ha] at hu
    rw [show (Solution.ledger d (E.run ha)).front = 4 * (E.run ha).events from
      shock_identity d E ha,←mul_sub,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<4),mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mp (hD a ha u hu)
  rw [aux,total_recovery]
  simp only [le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm _ (4:ℝ),mul_assoc]

theorem optimal (i : I) (hi : ∀ j, o.noise (p i) ≤ o.noise (p j)) :
    IsLeast {r | possible d E p r} (4*(-E.start) * o.risk (p i)) := by
  have hpos := mul_pos (by norm_num : (0:ℝ)<4) (neg_pos.mpr E.early)
  have small : o.risk (p i) ≤ o.radius := by
    rcases lt_or_ge (2*o.noise (p i)) (o.G-1) with e|e
    · exact ((improvement _).mpr e).le
    exact (futile _ e).le
  refine ⟨(attainable_front d E p _).mpr (.inr ⟨i,le_rfl⟩),fun r hr => ?_⟩
  rcases (attainable_front d E p _).mp hr with u|⟨j,hj⟩
  · exact (mul_le_mul_of_nonneg_left small hpos.le).trans u
  exact (mul_le_mul_of_nonneg_left (risk_mono _ (hi j)) hpos.le).trans hj

theorem impossible_exact (hp : ∀ i, 0 < (p i).error) :
    ¬ possible d E p 0 := by
  rw [attainable_front d E p]
  have ht := mul_pos (by norm_num : (0:ℝ)<4) (neg_pos.mpr E.early)
  rintro (e|⟨i,e⟩)
  · exact (not_le.mpr (mul_pos ht o.radius_pos)) e
  have h₁ : o.risk (p i) ≤ 0 := nonpos_of_mul_nonpos_right e ht
  obtain ⟨k,hk⟩ := (exact_iff p).mp ((attainable p 0).mpr (.inr ⟨i,h₁⟩))
  exact (hp k).ne' hk

theorem absolute_limit :
    IsLeast {r | ∃ predict : Capture → ℝ, ∀ a, ∀ ha : Fits o a,
      |predict (record d (E.run ha))-(Solution.ledger d (E.run ha)).front| ≤ r}
      (4*(-E.start)*o.radius) := by
  let p₀ : Empty → o.Probe := Empty.elim
  constructor
  · refine ⟨fun _ => 4*((-E.start)*o.center+E.tail),fun a ha => ?_⟩
    rw [show (Solution.ledger d (E.run ha)).front = 4*(E.run ha).events from
      shock_identity d E ha,E.events,←mul_sub,add_sub_add_right_eq_sub,
      ←mul_sub,abs_mul,abs_mul,abs_of_pos (neg_pos.mpr E.early),
      abs_of_pos (by norm_num : (0:ℝ)<4),←mul_assoc]
    exact mul_le_mul_of_nonneg_left (o.minimax.1 a ha)
      (mul_nonneg (by norm_num) (neg_pos.mpr E.early).le)
  rintro r ⟨F,hF⟩
  have hr : possible d E p₀ r := by
    refine ⟨fun c => .report (F c),fun a ha v hv => ?_⟩
    change v = F (record d (E.run ha)) at hv
    rw [hv]
    exact hF a ha
  rcases (attainable_front d E p₀ r).mp hr with t|⟨i,_⟩
  · exact t
  exact i.elim

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.attainable_front
#print axioms Kasumi.Impact.Film.optimal
#print axioms Kasumi.Impact.Film.impossible_exact
#print axioms Kasumi.Impact.Film.absolute_limit
