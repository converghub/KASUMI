import medium_fb_rates

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set Filter Driven
open scoped Topology NNReal

variable {n : ℕ} (S : Model n) {z : Phase n} {x : ℝ → Phase n} {t : ℝ}

theorem kinetic_sum_rate (hz : x t ∈ admissible n) (hx : HasDerivAt x (flow S (x t)) t) :
    HasDerivAt (fun u => ∑ i, kinetic S (x u) i)
      ((∑ i, D (x t) i * pressure S (x t) i) -
        h (x t) * pressure S (x t) (Fin.last n)) t := by
  have r := HasDerivAt.sum (u := Finset.univ) (A := fun i u => kinetic S (x u) i)
    (fun i _ => kinetic_rate S hz hx i)
  rw [Finset.sum_sub_distrib,adjoint] at r
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_true,D] using r

/-- Pairing of the pressure and volume differences cancels all face
powers, including the pressure computed at the moving wall. -/
theorem energy_rate (hz : x t ∈ admissible n) (hx : HasDerivAt x (flow S (x t)) t) :
    HasDerivAt (fun u => energy S (x u))
      (-S.p (x t).1 * h (x t) - loss S (x t)) t := by
  have r := shell_rate (q := fun u => q (x u)) (h := fun u => h (x u)) S.good
    (q_pos hz _) (Q_rate S hx _) (H_rate S hx _)
  rw [wall_balance S hz] at r
  refine (((inside_rate S hz hx).add (kinetic_sum_rate S hz hx)).add r).congr_deriv ?_
  unfold loss
  ring

theorem heat_nonneg (hz : z ∈ admissible n) : 0 ≤ heatBulk S z ∧ 0 ≤ loss S z := by
  obtain ⟨_,hd,hμ,hη⟩ := shell_positive S.good (show 0 < q z from q_pos hz _) (h z)
  exact ⟨Finset.sum_nonneg (fun i _ => div_nonneg (mul_nonneg (S.bulk i) (sq_nonneg _))
    (hz i).1.le), add_nonneg (add_nonneg hd hμ) hη⟩

theorem mass_pos (hz : z ∈ admissible n) : 0 < loadMass S.d (q z) :=
  S.good.mass (q_pos hz _)

theorem lower (hz : z ∈ admissible n) :
    0 ≤ energy S z ∧ loadMass S.d (q z) * h z ^ 2 / 2 ≤ energy S z ∧
    ∀ i, internal z i ≤ energy S z ∧ kinetic S z i ≤ energy S z := by
  have ki (i) : 0 ≤ kinetic S z i :=
    div_nonneg (mul_nonneg (m_nonneg S i) (sq_nonneg _))
      (mul_nonneg zero_le_two (q_pos hz i).le)
  have ui (i) : 0 ≤ internal z i := (div_pos (hz i).2 (hz i).1).le
  have hk : 0 ≤ ∑ i, kinetic S z i := Finset.sum_nonneg (fun i _ => ki i)
  have hu : 0 ≤ inside z := Finset.sum_nonneg (fun i _ => ui i)
  have hs := (shell_positive S.good (show 0 < q z from q_pos hz _) (h z)).1
  have ha : 0 ≤ loadMass S.d (q z) * h z ^ 2 / 2 :=
    div_nonneg (mul_nonneg (mass_pos S hz).le (sq_nonneg _)) zero_le_two
  have hb : loadMass S.d (q z) * h z ^ 2 / 2 ≤ energy S z :=
    hs.trans (le_add_of_nonneg_left (add_nonneg hu hk))
  refine ⟨ha.trans hb,hb,fun i => ?_⟩
  have he : inside z + ∑ j, kinetic S z j ≤ energy S z :=
    le_add_of_nonneg_right (ha.trans hs)
  exact ⟨(Finset.single_le_sum (f := internal z) (fun j _ => ui j)
    (Finset.mem_univ i)).trans ((le_add_of_nonneg_right hk).trans he),
    (Finset.single_le_sum (f := kinetic S z) (fun j _ => ki j)
    (Finset.mem_univ i)).trans ((le_add_of_nonneg_left hu).trans he)⟩

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.kinetic_sum_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.energy_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.heat_nonneg
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.mass_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.lower
