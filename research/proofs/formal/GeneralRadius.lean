import GeneralAmbiguity

/-! Lifting the fixed-material obstruction to any background solution,
any nonnegative test and any three common numerical readouts. -/
noncomputable section
namespace Kasumi.General
open Coupled MeasureTheory Finset

variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I]
  {p : Flow C E I} {φ : Scalar}

theorem window_nn {g : Geometry C E} (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ g.window φ :=
  sum_nonneg fun _ _ => integral_nonneg hφ

theorem locked (p : Flow C E I) (φ : Scalar) (d : Readouts) (U : ℝ)
    {a b c e : ℝ} (h : a^2 + b^2 = c^2 + e^2) :
    (p.overlay a b U).snapshot = (p.overlay c e U).snapshot ∧
    (p.overlay a b U).reversible φ = (p.overlay c e U).reversible φ ∧
    (p.overlay a b U).outflow φ = (p.overlay c e U).outflow φ ∧
    ∀ i : Fin 8, i ≠ 2 → i ≠ 3 →
      (p.overlay a b U).eight φ d i = (p.overlay c e U).eight φ d i := by
  have m := overlay_equal a b U p h
  have th := congrArg (fun u => u.2.2.2.1) m
  change (p.overlay a b U).sumCurrent Bulk.Field.thermal =
    (p.overlay c e U).sumCurrent Bulk.Field.thermal at th
  have ctr (k : Slot) : (p.overlay a b U).term φ k = (p.overlay c e U).term φ k := by
    rw [Flow.term, Flow.term, th]
    rfl
  have cw (f g : ℝ) : (p.overlay f g U).reversible φ = p.reversible φ := by
    simp only [Flow.reversible, Geometry.body, overlay_compression, (overlay_sheets p f g U).1]
    rfl
  have dr (f g : ℝ) : (p.overlay f g U).drag = p.drag :=
    funext fun _ => funext fun _ => overlay_drag p f g U _ _
  refine ⟨m, (cw a b).trans (cw c e).symm, sum_congr rfl (fun j _ => ctr j.succ), ?_⟩
  obtain ⟨_, j, k⟩ := overlay_sheets p a b U
  obtain ⟨_, l, n⟩ := overlay_sheets p c e U
  intro i h2 h3
  fin_cases i <;> simp +decide [Flow.eight, j, k, l, n, dr, Flow.growth, ctr] at h2 h3 ⊢
  all_goals rfl

theorem component_error (t : Test p.geo.zone φ) (q : FiniteHeat p φ)
    (d : Readouts) (U : ℝ) {a b c e : ℝ} (h : a^2 + b^2 = c^2 + e^2)
    (i : Fin 8) :
    (p.overlay a b U).eight φ d i - (p.overlay c e U).eight φ d i =
      if i = 2 then 2 * (a^2 - c^2) * p.geo.window φ else
      if i = 3 then -2 * (a^2 - c^2) * p.geo.window φ else 0 := by
  split
  · subst i
    rw [overlay_fluid _ _ _ t q, overlay_fluid _ _ _ t q]
    ring
  · rename_i h2
    split
    · subst i
      rw [overlay_solid _ _ _ t q, overlay_solid _ _ _ t q]
      linear_combination 4 * p.geo.window φ * h
    · rename_i h3
      rw [(locked p φ d U h).2.2.2 i h2 h3, sub_self]

theorem radial_minimax (t : Test p.geo.zone φ) (q : FiniteHeat p φ)
    (hφ : ∀ x, 0 ≤ φ x) (d : Readouts) (U : ℝ) {L : ℝ} (hL : 0 ≤ L) (R : ℝ) :
    (∃ u v : ℝ, u^2 + v^2 = L ∧ ∀ a b : ℝ, a^2 + b^2 = L → ∀ i,
       |(p.overlay u v U).eight φ d i - (p.overlay a b U).eight φ d i| ≤ R) ↔
      L * p.geo.window φ ≤ R := by
  have hn : 0 ≤ p.geo.window φ := window_nn hφ
  constructor
  · rintro ⟨u, v, _, hb⟩
    have h₁ := (abs_le.mp (hb (Real.sqrt L) 0 (by simp [Real.sq_sqrt hL]) 2)).1
    have h₂ := (abs_le.mp (hb 0 (Real.sqrt L) (by simp [Real.sq_sqrt hL]) 2)).2
    rw [overlay_fluid (Real.sqrt L) 0 U t q, Real.sq_sqrt hL] at h₁
    rw [overlay_fluid 0 (Real.sqrt L) U t q] at h₂
    linarith only [h₁,h₂]
  intro hr
  let u := Real.sqrt (L/2)
  have hu : u^2 = L/2 := Real.sq_sqrt (by positivity)
  have ht : u^2 + u^2 = L := by rw [hu, add_halves]
  refine ⟨u, u, ht, ?_⟩
  intro a b hab i
  rw [component_error t q d U (ht.trans hab.symm) i, hu]
  apply le_trans _ hr
  have h₁ := mul_nonneg (sq_nonneg a) hn
  have h₂ := mul_nonneg (sq_nonneg b) hn
  have eq := congrArg (· * p.geo.window φ) hab
  dsimp only at eq
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [h₁,h₂,eq]

end Kasumi.General
#print axioms Kasumi.General.window_nn
#print axioms Kasumi.General.locked
#print axioms Kasumi.General.component_error
#print axioms Kasumi.General.radial_minimax
