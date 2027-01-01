import shear_pulse

/-! The cubic is specified solely by endpoint values and slopes.
The finite sum supplies a global C¹ representation of the interpolant,
proved equal to the sampled formula on every closed mesh cell. -/
noncomputable section
namespace Kasumi.Antiplane
open Set

def hermite (l r q : ℝ) :=
  ((r-q)^2 * ((r-l+2*(q-l))*unitPulse l + (q-l)*(r-l)*pulseGradient l) +
    (q-l)^2 * ((r-l+2*(r-q))*unitPulse r + (q-r)*(r-l)*pulseGradient r)) / (r-l)^3

set_option maxHeartbeats 600000 in
theorem hermite_identity {l r q : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1)
    (hlr : l < r) (hq : q ∈ Icc l r) :
    unitPulse q - hermite l r q = 16*(q-l)^2*(r-q)^2 := by
  have h : q ∈ Icc (0:ℝ) 1 := ⟨hl.trans hq.1,hq.2.trans hr⟩
  have h₀ : l ∈ Icc (0:ℝ) 1 := ⟨hl,hlr.le.trans hr⟩
  have h₁ : r ∈ Icc (0:ℝ) 1 := ⟨hl.trans hlr.le,hr⟩
  simp only [hermite,unitPulse,if_pos h,if_pos h₀,if_pos h₁,pulseGradient]
  have hn := sub_pos.mpr hlr
  field_simp
  ring

theorem hermite_error {l r q h : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1)
    (hlr : l < r) (hq : q ∈ Icc l r) (hh : r-l ≤ h) :
    hermite l r q ∈ Icc 0 1 ∧ |hermite l r q - unitPulse q| ≤ h^4 := by
  have he := hermite_identity hl hr hlr hq
  have hp : 0 ≤ 16*(q-l)^2*(r-q)^2 := by positivity
  have hn := sub_nonneg.mpr hq.1
  have hm := sub_nonneg.mpr hq.2
  have hv := mul_le_mul (by linarith only [hl] : q-l ≤ q)
    (by linarith only [hr] : r-q ≤ 1-q) hm (hl.trans hq.1)
  have hrq := pow_le_pow_left₀ (mul_nonneg hn hm) hv 2
  have hlq : 4*((q-l)*(r-q)) ≤ h^2 := by
    have h₀ := pow_le_pow_left₀ (sub_nonneg.mpr hlr.le) hh 2
    linarith only [h₀,sq_nonneg ((q-l)-(r-q))]
  have h₁ := pow_le_pow_left₀ (by positivity) hlq 2
  refine ⟨⟨?_,by linarith only [he,hp,(pulse_bounds q).2]⟩,?_⟩
  · have hq' : q ∈ Icc (0:ℝ) 1 := ⟨hl.trans hq.1,hq.2.trans hr⟩
    rw [unitPulse,if_pos hq'] at he
    linarith only [he,hrq]
  · rw [abs_sub_comm,he,abs_of_nonneg hp]
    linarith only [h₁]

def knot (N i : ℕ) : ℝ := (i:ℝ)/N

def interp (N : ℕ) (q : ℝ) :=
  unitPulse q - ∑ i ∈ Finset.range N, cellPulse (knot N i) (knot N (i+1)) q

theorem interp_smooth (N : ℕ) : ContDiff ℝ 1 (interp N) :=
  pulse_smooth.sub (ContDiff.sum fun _ _ => cellPulse_smooth _ _)

theorem knot_strict {N : ℕ} (hn : 0 < N) : StrictMono (knot N) := by
  intro i j h
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by positivity)

theorem knot_last {N : ℕ} (hn : 0 < N) : knot N N = 1 := by
  unfold knot
  exact div_self (by positivity)

theorem knot_first (N : ℕ) : knot N 0 = 0 := by simp [knot]

theorem grid_contains {q : ℝ} {N : ℕ} (hn : 0 < N) (hq : q ∈ Icc 0 1) :
    ∃ i < N, q ∈ Icc (knot N i) (knot N (i+1)) := by
  have cover (j : ℕ) (hj : knot N 0 ≤ q) (hr : q < knot N j) :
      ∃ i < j, q ∈ Icc (knot N i) (knot N (i+1)) := by
    induction j with
    | zero => exact (not_le_of_gt hr hj).elim
    | succ j ih =>
      rcases lt_or_ge q (knot N j) with h|h
      · obtain ⟨i,hi,ha⟩ := ih h
        exact ⟨i,hi.trans (Nat.lt_succ_self j),ha⟩
      · exact ⟨j,Nat.lt_succ_self j,h,hr.le⟩
  rcases hq.2.eq_or_lt with h|h
  · refine ⟨N-1,Nat.sub_lt hn (by decide),?_⟩
    rw [Nat.sub_add_cancel hn,h,← knot_last hn]
    exact ⟨(knot_strict hn).monotone (Nat.sub_le N 1),le_rfl⟩
  · exact cover N (by rw [knot_first]; exact hq.1) (by rwa [knot_last hn])

theorem interp_support {N : ℕ} (hn : 0 < N) : Localized (interp N) := by
  intro q hq
  have hm := (knot_strict hn).monotone
  rw [interp,pulse_support q hq,Finset.sum_eq_zero,sub_zero]
  intro i hi
  apply cellPulse_zero (hm (Nat.le_succ i))
  rcases hq with hq|hq
  · exact Or.inl (hq.trans ((knot_first N).symm.trans_le (hm (Nat.zero_le i))))
  · exact Or.inr ((hm (Finset.mem_range.mp hi)).trans ((knot_last hn).trans_le hq))

theorem interp_cell {N i : ℕ} (hn : 0 < N) (hi : i < N) {q : ℝ}
    (hq : q ∈ Icc (knot N i) (knot N (i+1))) :
    interp N q = hermite (knot N i) (knot N (i+1)) q := by
  have hm := (knot_strict hn).monotone
  have h := hermite_identity ((knot_first N).symm.trans_le (hm (Nat.zero_le i)))
    ((hm hi).trans_eq (knot_last hn)) (knot_strict hn (Nat.lt_succ_self i)) hq
  rw [interp,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · rw [cellPulse,positiveSquare,max_eq_left
      (mul_nonneg (sub_nonneg.mpr hq.1) (sub_nonneg.mpr hq.2))]
    linarith only [h]
  · intro j _ hj
    apply cellPulse_zero (hm (Nat.le_succ j))
    rcases lt_or_gt_of_ne hj with hj|hj
    · exact Or.inr ((hm hj).trans hq.1)
    · exact Or.inl (hq.2.trans (hm hj))

theorem interp_error {N : ℕ} (hn : 0 < N) (q : ℝ) :
    interp N q ∈ Icc 0 1 ∧ |interp N q - unitPulse q| ≤ (1/(N:ℝ))^4 := by
  by_cases hq : q ∈ Icc (0:ℝ) 1
  · obtain ⟨i,hi,he⟩ := grid_contains hn hq
    rw [interp_cell hn hi he]
    have hm := (knot_strict hn).monotone
    refine hermite_error ((knot_first N).symm.trans_le (hm (Nat.zero_le i)))
      ((hm hi).trans_eq (knot_last hn)) (knot_strict hn (Nat.lt_succ_self i)) he ?_
    simp only [knot,Nat.cast_add,Nat.cast_one,add_div]
    linarith
  · have hu : q ≤ 0 ∨ 1 ≤ q := by
      by_cases h : q ≤ 0
      · exact .inl h
      · exact .inr (le_of_not_gt (fun h' => hq ⟨(not_le.mp h).le,h'.le⟩))
    rw [interp_support hn q hu,pulse_support q hu]
    simp only [mem_Icc,le_refl,zero_le_one,and_self,sub_self,abs_zero,true_and]
    positivity

def cellSlope (l r q : ℝ) := 32 * max ((q-l)*(r-q)) 0 * ((r-q)-(q-l))

theorem cell_rate (l r q : ℝ) : HasDerivAt (cellPulse l r) (cellSlope l r q) q := by
  have h := ((hasDerivAt_id' q).sub_const l).mul ((hasDerivAt_id' q).const_sub r)
  apply (((positiveSquare_rate _).comp q h).const_mul 16).congr_deriv
  dsimp [cellSlope]
  ring

theorem slope_off {l r q : ℝ} (h : l ≤ r) (hq : q ≤ l ∨ r ≤ q) :
    cellSlope l r q = 0 := by
  have h' : (q-l)*(r-q) ≤ 0 := by
    rcases hq with hq|hq
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (sub_nonneg.mpr (hq.trans h))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h.trans hq)) (sub_nonpos.mpr hq)
  simp only [cellSlope,max_eq_right h',mul_zero,zero_mul]

theorem slope_inside {l r q h : ℝ} (hq : q ∈ Icc l r) (hh : r-l ≤ h) :
    |cellSlope l r q| ≤ 8*h^3 := by
  have hn := sub_nonneg.mpr hq.1
  have hm := sub_nonneg.mpr hq.2
  have hp := mul_nonneg hn hm
  have h₁ := pow_le_pow_left₀ (sub_nonneg.mpr (hq.1.trans hq.2)) hh 2
  have h₂ : 32*((q-l)*(r-q)) ≤ 8*h^2 := by
    linarith only [h₁,sq_nonneg ((q-l)-(r-q))]
  have h₃ : |(r-q)-(q-l)| ≤ h := abs_le.mpr
    ⟨by linarith only [hh,hm],by linarith only [hh,hn]⟩
  rw [cellSlope,max_eq_left hp,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 32*((q-l)*(r-q)))]
  exact (mul_le_mul h₂ h₃ (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem interp_deriv (N : ℕ) (q : ℝ) :
    deriv (interp N) q = deriv unitPulse q -
      ∑ i ∈ Finset.range N, cellSlope (knot N i) (knot N (i+1)) q := by
  exact (((pulse_smooth.differentiable le_rfl q).hasDerivAt).sub
    (HasDerivAt.sum (u := Finset.range N)
      fun i _ => cell_rate (knot N i) (knot N (i+1)) q)).deriv

theorem interp_gradient {N : ℕ} (hn : 0 < N) (q : ℝ) :
    |deriv (interp N) q - deriv unitPulse q| ≤ 8*(1/(N:ℝ))^3 := by
  have hm := (knot_strict hn).monotone
  rw [interp_deriv,sub_right_comm,sub_self,zero_sub,abs_neg]
  by_cases hq : q ∈ Icc (0:ℝ) 1
  · obtain ⟨i,hi,he⟩ := grid_contains hn hq
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · apply slope_inside he
      simp only [knot,Nat.cast_add,Nat.cast_one,add_div]
      linarith
    · intro j _ hj
      apply slope_off (hm (Nat.le_succ j))
      rcases lt_or_gt_of_ne hj with hj|hj
      · exact Or.inr ((hm hj).trans he.1)
      · exact Or.inl (he.2.trans (hm hj))
  · rw [Finset.sum_eq_zero,abs_zero]
    · positivity
    · intro i hi
      apply slope_off (hm (Nat.le_succ i))
      rcases le_total q 0 with h|h
      · exact Or.inl (h.trans ((knot_first N).symm.trans_le (hm (Nat.zero_le i))))
      have hu : 1 ≤ q := le_of_not_gt (fun h' => hq ⟨h,h'.le⟩)
      exact Or.inr ((hm (Finset.mem_range.mp hi)).trans ((knot_last hn).trans_le hu))

theorem interp_at_knot {N : ℕ} (hn : 0 < N) (j : ℕ) :
    interp N (knot N j) = unitPulse (knot N j) ∧
      deriv (interp N) (knot N j) = deriv unitPulse (knot N j) := by
  have hm := (knot_strict hn).monotone
  have he (i : ℕ) : knot N j ≤ knot N i ∨ knot N (i+1) ≤ knot N j :=
    (le_or_gt j i).imp (fun h => hm h) (fun h => hm h)
  rw [interp_deriv,interp]
  constructor
  · rw [Finset.sum_eq_zero (fun i _ => cellPulse_zero (hm (Nat.le_succ i)) (he i)),sub_zero]
  · rw [Finset.sum_eq_zero (fun i _ => slope_off (hm (Nat.le_succ i)) (he i)),sub_zero]

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.hermite_identity
#print axioms Kasumi.Antiplane.hermite_error
#print axioms Kasumi.Antiplane.interp_smooth
#print axioms Kasumi.Antiplane.knot_strict
#print axioms Kasumi.Antiplane.knot_last
#print axioms Kasumi.Antiplane.knot_first
#print axioms Kasumi.Antiplane.grid_contains
#print axioms Kasumi.Antiplane.interp_support
#print axioms Kasumi.Antiplane.interp_cell
#print axioms Kasumi.Antiplane.interp_error
#print axioms Kasumi.Antiplane.cell_rate
#print axioms Kasumi.Antiplane.slope_off
#print axioms Kasumi.Antiplane.slope_inside
#print axioms Kasumi.Antiplane.interp_deriv
#print axioms Kasumi.Antiplane.interp_gradient
#print axioms Kasumi.Antiplane.interp_at_knot
