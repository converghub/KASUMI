import SimplexDualPair

/-! A reference-free enclosure for an arbitrary linear observation of
the graph projection. The radius uses a product of primal and dual
gaps. Either gap may vanish independently. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} [Fintype C] [DecidableEq C] {π : Pairs C I}
  {W r t D : Occurrence C I → ℝ} {p : C → ℝ}

theorem pair_cauchy (g : Grounded π W) (u v : Occurrence C I → ℝ) :
    (fluxPair π W u v)^2 ≤ effort π W u * effort π W v := by
  have hn (s : Occurrence C I → ℝ) (z : Occurrence C I) (_ : z ∈ univ) :
      0 ≤ edgeWeight π z * s z ^ 2 / W z :=
    div_nonneg (mul_nonneg (edgeWeight_pos π z).le (sq_nonneg _)) (g.nonnegative _)
  have hh (z : Occurrence C I) (_ : z ∈ univ) :
      (edgeWeight π z * u z * v z / W z)^2 =
      (edgeWeight π z * u z ^ 2 / W z)*(edgeWeight π z * v z ^ 2 / W z) := by ring
  have h := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (hn u) (hn v) hh
  rw [fluxPair,effort,effort,div_pow,div_mul_div_comm,sq (2:ℝ)]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem pair_center (π : Pairs C I) (W A D P S Q : Occurrence C I → ℝ) :
    fluxPair π W (A-D) (P+P-S-Q) =
      2*fluxPair π W A (P-S) - fluxPair π W (A+D) (Q-S) +
        2*(fluxPair π W Q D - fluxPair π W P D) := by
  unfold fluxPair
  simp only [Pi.add_apply,Pi.sub_apply,div_eq_mul_inv,sum_mul,mul_sum,
    ← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro z _
  ring

def goalCenter (π : Pairs C I) (W L S Q A D w : Occurrence C I → ℝ) :=
  readout L (S-w) + fluxPair π W (A+D) (Q-S)/2

theorem goal_identity (g : Grounded π W) (hr : Signed π r)
    (hp : net (projected π W r p) = 0) (ht : Feasible π W r t)
    (hD : Feasible π W 0 D) (L w : Occurrence C I → ℝ) (q y : C → ℝ) :
    let P := projected π W r p
    let Q := projected π W r q
    let A := projected π W (dualRaw π W L) y
    2*(readout L (P-w) - goalCenter π W L t Q A D w) =
      fluxPair π W (A-D) (P+P-t-Q) := by
  have hgap := feasible_gap (projected_feasible g hr hp) ht
  dsimp only
  rw [pair_center,pair_projection hgap,dual_functional hgap,
    pair_projection hD,pair_projection hD,goalCenter,readout_sub,readout_sub,readout_sub]
  ring

def GoalCertificate (π : Pairs C I) (W r t L D : Occurrence C I → ℝ) (q y : C → ℝ) (b : ℝ) :=
  0 ≤ b ∧ effort π W (projected π W (dualRaw π W L) y-D) *
    effort π W (t-projected π W r q) ≤ b^2

theorem goal_estimate (g : Grounded π W) (hr : Signed π r)
    (hp : net (projected π W r p) = 0) (ht : Feasible π W r t)
    (hD : Feasible π W 0 D) (L w : Occurrence C I → ℝ) (q y : C → ℝ)
    {b : ℝ} (hb : GoalCertificate π W r t L D q y b) :
    let P := projected π W r p
    let Q := projected π W r q
    let A := projected π W (dualRaw π W L) y
    |readout L (P-w) - goalCenter π W L t Q A D w| ≤ b/2 := by
  dsimp only
  rw [le_div_iff₀ (by norm_num),mul_comm,
    show (2:ℝ) = |2| from (abs_of_pos (by norm_num)).symm,← abs_mul]
  apply (sq_le_sq₀ (abs_nonneg _) hb.1).mp
  rw [sq_abs,goal_identity g hr hp ht hD L w q y]
  apply le_trans (pair_cauchy g _ _)
  rw [sphere g hr hp ht q]
  exact hb.2

end Kasumi.Simplex

#print axioms Kasumi.Simplex.pair_cauchy
#print axioms Kasumi.Simplex.pair_center
#print axioms Kasumi.Simplex.goal_identity
#print axioms Kasumi.Simplex.goal_estimate
