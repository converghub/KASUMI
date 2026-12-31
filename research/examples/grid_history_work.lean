import grid_history_estimate
import grid_history_triangle

noncomputable section
namespace Kasumi.Grid.Mesh.History
open Set Filter MeasureTheory
open scoped NNReal Topology

variable {I R : Type} [Fintype I] [Fintype R]
  {g : Mesh I R} {f : ℝ → Field I} {x y z : ℝ → State I} {t h C : ℝ}

/-- This kinetic input does no direct work on the displacement coordinates. -/
def injection (g : Mesh I R) (q : Field I) : State I :=
  (0, fun i => q i/g.mass i)

theorem rate_split (g : Mesh I R) (q : Field I) (u : State I) :
    g.rate q u = g.rate 0 u + injection g q := by
  refine Prod.ext ?_ ?_
  · exact (add_zero _).symm
  funext i
  simp only [rate, injection, Prod.snd_add, Pi.add_apply, Pi.zero_apply]
  ring

theorem input_pairing (g : Mesh I R) (q : Field I) (u : State I) :
    mixed g u (injection g q) = pairing q u.2 := by
  have zero_row (r : R) : g.row 0 r = 0 := by simp [row]
  simp only [mixed, injection, zero_row, mul_zero, Finset.sum_const_zero, add_zero, pairing]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := g.positive i
  field_simp
  ring

theorem applied_balance (g : Mesh I R) (q : Field I) (u : State I) :
    mixed g u (g.rate q u) = pairing q u.2 - g.power u.2 := by
  rw [rate_split, rate_balance, input_pairing]

def workDone (h : ℝ) (f : ℝ → Field I) (x : ℝ → State I) :=
  ∫ t in (0:ℝ)..h, pairing (f t) (x t).2

theorem integral_balance (hh : 0 ≤ h) (hf : ContinuousOn f (Icc 0 h)) (hx : Trace g h f x) :
    g.square (x h) - g.square (x 0) + 2*loss g h x = 2*workDone h f x := by
  have c := trace_continuous hx
  have i : IntervalIntegrable (fun t => pairing (f t) (x t).2) volume 0 h := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh]
    unfold pairing
    apply continuousOn_finset_sum
    intro j _
    exact (continuousOn_pi.mp hf j).mul (continuousOn_pi.mp c.snd j)
  have j := power_integrable g hh c
  have v : (∫ t in (0:ℝ)..h, 2*(pairing (f t) (x t).2-g.power (x t).2)) =
      g.square (x h) - g.square (x 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh
      ((continuous_square g).comp_continuousOn c) ?_ ((i.sub j).const_mul _)
    intro s hs
    rw [← applied_balance]
    exact (square_deriv g (hx s (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub i j] at v
  unfold loss workDone
  linarith only [v]

theorem heat_error_of {A B D S d : ℝ} (p : Triple A B D) (hu : D ≤ S)
    (hb : 2 * S ≤ d^2) (hd : 0 ≤ d) :
    |Real.sqrt A - Real.sqrt B| ≤ d / Real.sqrt 2 := by
  refine (root_distance p).trans ?_
  rw [le_div_iff₀' (by positivity : (0:ℝ) < Real.sqrt 2),
    ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_le_iff]
  exact ⟨hd,(mul_le_mul_of_nonneg_left hu (by norm_num)).trans hb⟩

theorem heat_bound (hx : Trace g h f x) (hy : Trial g h f y z) (hh : 0 ≤ h) (k : Fin 4) :
    |Real.sqrt (dose g h k y) - Real.sqrt (dose g h k x)| ≤
      (g.energyNorm (y 0 - x 0) + spend g h z) / Real.sqrt 2 := by
  have cx := trace_continuous hx
  have cy := trial_continuous hy
  apply heat_error_of (dose_triple g hh cx cy k) (dose_le_loss g hh (cy.sub cx) k)
  · exact (le_add_of_nonneg_left (g.square_nonneg _)).trans
      (energy_loss hx hy (right_mem_Icc.mpr hh))
  exact add_nonneg (Real.sqrt_nonneg _) (spend_nonneg _ hh _)

end Kasumi.Grid.Mesh.History
end

#print axioms Kasumi.Grid.Mesh.History.rate_split
#print axioms Kasumi.Grid.Mesh.History.input_pairing
#print axioms Kasumi.Grid.Mesh.History.applied_balance
#print axioms Kasumi.Grid.Mesh.History.integral_balance
#print axioms Kasumi.Grid.Mesh.History.heat_error_of
#print axioms Kasumi.Grid.Mesh.History.heat_bound
