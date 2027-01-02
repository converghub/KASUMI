import medium_fb_model

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set Filter Driven
open scoped Topology NNReal

variable {n : ℕ} (S : Model n) {z : Phase n} {x : ℝ → Phase n} {t : ℝ}

theorem Q_rate (hx : HasDerivAt x (flow S (x t)) t) (i : Fin (n+1)) :
    HasDerivAt (fun u => Q (x u) i) (2 * H (x t) i) t :=
  hasDerivAt_pi.mp (first_rate (second_rate hx)) i

theorem H_rate (hx : HasDerivAt x (flow S (x t)) t) (i : Fin (n+1)) :
    HasDerivAt (fun u => H (x u) i) (accel S (x t) i) t :=
  hasDerivAt_pi.mp (first_rate (second_rate (second_rate hx))) i

theorem K_rate (hx : HasDerivAt x (flow S (x t)) t) (i : Fin (n+1)) :
    HasDerivAt (fun u => K (x u) i) (S.κ i * D (x t) i ^ 2) t :=
  hasDerivAt_pi.mp (second_rate (second_rate (second_rate hx))) i

theorem V_rate (hx : HasDerivAt x (flow S (x t)) t) (i : Fin (n+1)) :
    HasDerivAt (fun u => V (x u) i) (D (x t) i) t := by
  unfold V D jump
  split_ifs with hi
  · exact (((Q_rate S hx i).sub (Q_rate S hx ⟨i.val-1, by omega⟩)).div_const 2).congr_deriv
      (by ring)
  · exact (((Q_rate S hx i).sub_const 0).div_const 2).congr_deriv (by ring)

theorem internal_rate (hz : x t ∈ admissible n) (hx : HasDerivAt x (flow S (x t)) t)
    (i : Fin (n+1)) :
    HasDerivAt (fun u => internal (x u) i) (-(D (x t) i * pressure S (x t) i)) t := by
  have hv := (hz i).1.ne'
  refine ((K_rate S hx i).div (V_rate S hx i) hv).congr_deriv ?_
  unfold pressure therm
  field_simp
  ring

theorem inside_rate (hz : x t ∈ admissible n) (hx : HasDerivAt x (flow S (x t)) t) :
    HasDerivAt (fun u => inside (x u))
      (-(∑ i, D (x t) i * pressure S (x t) i)) t := by
  rw [← Finset.sum_neg_distrib]
  exact HasDerivAt.sum (A := fun i u => internal (x u) i)
    (fun i _ => internal_rate S hz hx i)

theorem gas_ledger (hz : x t ∈ admissible n) (hx : HasDerivAt x (flow S (x t)) t) :
    HasDerivAt (fun u => inside (x u)) (compression (x t) + heatBulk S (x t)) t := by
  refine (inside_rate S hz hx).congr_deriv ?_
  unfold compression heatBulk
  rw [← Finset.sum_neg_distrib,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold pressure
  ring

theorem kinetic_rate (hz : x t ∈ admissible n) (hx : HasDerivAt x (flow S (x t)) t)
    (i : Fin (n+1)) : HasDerivAt (fun u => kinetic S (x u) i)
      (H (x t) i * force (pressure S (x t)) i -
        if i = Fin.last n then h (x t) * pressure S (x t) (Fin.last n) else 0) t := by
  have hq := (q_pos hz i).ne'
  refine ((((H_rate S hx i).pow 2).const_mul (S.m i)).div
    ((Q_rate S hx i).const_mul 2) (mul_ne_zero two_ne_zero hq)).congr_deriv ?_
  by_cases e : i = Fin.last n
  · simp [e,S.wall,force_last,h]
  have hm := (S.interior i e).ne'
  simp only [accel,if_neg e,sub_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Q_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.H_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.K_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.V_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.internal_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.inside_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.gas_ledger
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.kinetic_rate
