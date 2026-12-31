import quad_samples

/-! Finite tag accuracy and smallest subdivision count for the propagated error. -/
noncomputable section

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Bound Budget
open Quadrature.Graph

namespace Trial
variable (q : Trial)

def shapeSlope : Fin 5 → ℚ :=
  ![sharpBoundQ 3 1 q.R (q.gradient 0) 0,
    cutSlopeQ 3 q.R (q.gradient 1) |q.s| (q.limits 0).drag,
    sharpBoundQ 4 1 q.R (q.gradient 2) 0,
    sharpBoundQ 3 1 q.R (q.gradient 3) 0,
    cutSlopeQ 3 q.R (q.gradient 4) |q.s| (q.limits 0).temp]

def pointSlope : Fin 5 → ℚ :=
  ![(2*q.R)^3*q.sensitivity 0,(2*q.R)^4*q.sensitivity 1,
    (2*q.R)^4*q.sensitivity 2,(2*q.R)^3*q.sensitivity 3,(2*q.R)^4*q.sensitivity 4]

def combined (v : Fin 5 → ℚ) :=
  v 0 + v 1 + (2+4*(q.b^2+q.a^2)) * v 2 + v 3 + v 4
def mesh := q.combined q.shapeSlope
def noise := q.combined q.pointSlope

theorem linear (v : Fin 5 → ℚ) :
    ∑ i, coefficients q.b q.a v i = q.combined v := by
  simp [combined,Fin.sum_univ_succ,coefficients,totals]
  ring

theorem scale_sharp (n N : ℕ) (r L s t : ℚ) :
    sharpBoundQ n N r L (s*t) = sharpBoundQ n 1 r L 0 / N + (2*r)^n*s*t := by
  simp [sharpBoundQ,boundQ]
  ring

theorem scale_cut (N : ℕ) (r L s t H J : ℚ) :
    cutBoundQ 3 N r L (s*t) H 0 J =
      cutSlopeQ 3 r L H J / N + (2*r)^4*s*t := by
  rw [cut_decomp]
  simp [cutNoiseQ,mul_assoc]

theorem pieces (N j : ℕ) (i : Fin 5) :
    q.costs N (q.limits j) i = q.shapeSlope i / N + q.pointSlope i * unit j := by
  fin_cases i
  · exact scale_sharp 3 N q.R _ _ _
  · exact scale_cut N q.R (q.gradient 1) (q.sensitivity 1) (unit j) |q.s| (q.limits j).drag
  · exact scale_sharp 4 N q.R _ _ _
  · exact scale_sharp 3 N q.R _ _ _
  · exact scale_cut N q.R (q.gradient 4) (q.sensitivity 4) (unit j) |q.s| (q.limits j).temp

theorem split_total (N j : ℕ) :
    q.total N (q.limits j) = q.mesh / N + q.noise * unit j := by
  rw [total,budgets,q.linear]
  unfold mesh noise combined
  simp only [q.pieces]
  ring

def needed (j : ℕ) (τ : ℚ) := ⌊q.mesh / (τ-q.noise*unit j)⌋₊ + 1

theorem needed_pos (j : ℕ) (τ : ℚ) : 0 < q.needed j τ := Nat.succ_pos _

theorem needed_iff {N : ℕ} (hn : 0 < N) (hm : 0 ≤ q.mesh) (j : ℕ) (τ : ℚ) :
    q.total N (q.limits j) < τ ↔ q.noise * unit j < τ ∧ q.needed j τ ≤ N := by
  have h : 0 < (N:ℚ) := by positivity
  rw [q.split_total]
  by_cases ht : q.noise * unit j < τ
  · rw [and_iff_right ht,needed,Nat.add_one_le_iff,
      Nat.floor_lt (div_nonneg hm (sub_pos.mpr ht).le),div_lt_iff₀ (sub_pos.mpr ht),
      ← lt_sub_iff_add_lt,div_lt_iff₀ h,mul_comm _ (N:ℚ)]
  have he := le_add_of_nonneg_left (a:=q.noise * unit j) (div_nonneg hm h.le)
  exact iff_of_false (not_lt.mpr ((not_lt.mp ht).trans he)) (fun hc => ht hc.1)

end Trial

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

open Bound Budget
open Quadrature.Graph
variable {q : Trial} {φ : Scalar} {g : Functions} {N : ℕ} {τ : ℚ}

namespace Regular
variable (h : Regular q φ)

include h in
theorem mesh_nonneg : 0 ≤ q.mesh := by
  have hr := h.size
  have t : toSpace (0 : Nodes 4) ∈ closedBall 0 (q.R:ℝ) := by
    rw [show toSpace (0 : Nodes 4) = 0 by ext; simp [toSpace]]
    exact mem_closedBall_self h.radius.le
  have c₁ := Rat.cast_nonneg.mp ((h.drag false).control _ t _ t).magnitude
  have c₂ := Rat.cast_nonneg.mp ((h.temp false).control _ t _ t).magnitude
  have j₁ : 0 ≤ (q.limits 0).drag := by
    change 0 ≤ 2*(q.dragCap Trial.roundoff).value
    exact mul_nonneg (by norm_num) c₁
  have j₂ : 0 ≤ (q.limits 0).temp := by
    change 0 ≤ 2*(q.energyCap Trial.roundoff).value
    exact mul_nonneg (by norm_num) c₂
  have h₀ := h.positive 0
  have h₁ := h.positive 1
  have h₂ := h.positive 2
  have h₃ := h.positive 3
  have h₄ := h.positive 4
  unfold Trial.mesh Trial.combined
  have p (i : Fin 5) : 0 ≤ q.shapeSlope i := by
    fin_cases i
    · change 0 ≤ sharpBoundQ 3 1 q.R (q.gradient 0) 0
      unfold sharpBoundQ boundQ
      positivity
    · change 0 ≤ cutSlopeQ 3 q.R (q.gradient 1) |q.s| (q.limits 0).drag
      unfold cutSlopeQ meanDistQ
      positivity
    · change 0 ≤ sharpBoundQ 4 1 q.R (q.gradient 2) 0
      unfold sharpBoundQ boundQ
      positivity
    · change 0 ≤ sharpBoundQ 3 1 q.R (q.gradient 3) 0
      unfold sharpBoundQ boundQ
      positivity
    · change 0 ≤ cutSlopeQ 3 q.R (q.gradient 4) |q.s| (q.limits 0).temp
      unfold cutSlopeQ meanDistQ
      positivity
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (p 0) (p 1))
    (mul_nonneg (by positivity) (p 2))) (p 3)) (p 4)

include h in
theorem accuracy_iff (hn : 0 < N) (j : ℕ) (τ : ℚ) :
    q.total N (q.limits j) < τ ↔ q.noise * unit j < τ ∧ q.needed j τ ≤ N :=
  q.needed_iff hn h.mesh_nonneg j τ

include h in
theorem finite_grid (hg : Matches φ g) (ht : 0 < τ) (d : Read) :
    let j := guardBits (q.noise/τ)
    let N := q.needed j τ
    let v := q.samples j g
    0 < N ∧ (∀ i, |q.trialField.eight φ (observed d) i - (q.eight N v d i:ℝ)| ≤
      (q.budgets N (q.limits j) i:ℝ)) ∧
    ∑ i, |q.trialField.eight φ (observed d) i - (q.eight N v d i:ℝ)| < (τ:ℝ) ∧
    (∀ m, 0 < m → (q.total m (q.limits j) < τ ↔ N ≤ m)) := by
  intro j N v
  have hj : q.noise * unit j < τ := choose ht q.noise
  have hn := q.needed_pos j τ
  have he := (h.accuracy_iff hn j τ).mpr ⟨hj,le_rfl⟩
  have hs := h.samples_valid hg hn j
  refine ⟨hn,h.all_values hg hn j d,(close_enough h hn hs d).trans_lt
    (Rat.cast_lt.mpr he),?_⟩
  intro m hm
  exact (h.accuracy_iff hm j τ).trans (and_iff_right hj)

end Regular

end Kasumi.Drive.Measurement

end

#print axioms Kasumi.Drive.Measurement.Trial.linear
#print axioms Kasumi.Drive.Measurement.Trial.scale_sharp
#print axioms Kasumi.Drive.Measurement.Trial.scale_cut
#print axioms Kasumi.Drive.Measurement.Trial.pieces
#print axioms Kasumi.Drive.Measurement.Trial.split_total
#print axioms Kasumi.Drive.Measurement.Trial.needed_pos
#print axioms Kasumi.Drive.Measurement.Trial.needed_iff
#print axioms Kasumi.Drive.Measurement.Regular.mesh_nonneg
#print axioms Kasumi.Drive.Measurement.Regular.accuracy_iff
#print axioms Kasumi.Drive.Measurement.Regular.finite_grid
