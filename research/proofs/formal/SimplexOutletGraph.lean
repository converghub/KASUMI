import SimplexEstimate

/-! A single budget for all positive-weight exterior faces. Their sum
is fixed by conservation. Cauchy-Schwarz is applied only once to the
pressure correction error, including every outlet simultaneously. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} [Fintype C] [DecidableEq C] {π : Pairs C I}
  {W r t : Occurrence C I → ℝ} {p q : C → ℝ}

def outlets (π : Pairs C I) (W : Occurrence C I → ℝ) :=
  univ.filter (fun z => π z = z ∧ 0 < W z)

theorem mem_outlets {z : Occurrence C I} :
    z ∈ outlets π W ↔ π z = z ∧ 0 < W z := by simp [outlets]

theorem budget_sum (g : Grounded π W) (s : Occurrence C I → ℝ) :
    ∑ z ∈ outlets π W, s z ^ 2 / W z ≤ effort π W s := by
  rw [effort,le_div_iff₀ (by norm_num),sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (outlets π W))
    (f := fun z => edgeWeight π z * s z ^ 2 / W z) (fun z _ _ =>
      div_nonneg (mul_nonneg (edgeWeight_pos _ _).le (sq_nonneg _)) (g.nonnegative _)))
  apply le_of_eq
  refine sum_congr rfl ?_
  intro z hz
  change s z ^ 2 / W z * 2 = edgeWeight π z * s z ^ 2 / W z
  rw [edgeWeight,if_pos (mem_outlets.mp hz).1]
  ring

theorem outlet_l1 (g : Grounded π W) (s : Occurrence C I → ℝ) :
    (∑ z ∈ outlets π W, |s z|)^2 ≤ (∑ z ∈ outlets π W, W z) * effort π W s := by
  have h (z : Occurrence C I) (hz : z ∈ outlets π W) :
      |s z|^2 = W z * (s z ^ 2 / W z) := by
    rw [sq_abs,mul_div_cancel₀ _ (mem_outlets.mp hz).2.ne']
  have hw (z : Occurrence C I) (_ : z ∈ outlets π W) := g.nonnegative z
  have hs (z : Occurrence C I) (_ : z ∈ outlets π W) :=
    div_nonneg (sq_nonneg (s z)) (g.nonnegative z)
  exact (sum_sq_le_sum_mul_sum_of_sq_eq_mul _ hw hs h).trans
    (mul_le_mul_of_nonneg_left (budget_sum g s) (sum_nonneg hw))

theorem outlet_balance (g : Grounded π W) (hr : Signed π r) (hn : net r = 0)
    (hf : ∀ z, W z = 0 → r z = 0) :
    ∑ z ∈ outlets π W, r z = 0 := by
  have he (z : Occurrence C I) :
      (if π z = z ∧ 0 < W z then r z else 0) = exterior π r z := by
    rcases (g.nonnegative z).eq_or_lt with h|h
    · simp [exterior,hf z h.symm]
    · simp [exterior,h]
  rw [outlets,sum_filter]
  simp only [he]
  rw [sum_exterior π _ hr]
  simpa [hn] using net_test r (fun _ => 1)

theorem common_discharge (g : Grounded π W) {s : Occurrence C I → ℝ}
    (hs : Feasible π W r s) (ht : Feasible π W r t) :
    ∑ z ∈ outlets π W, s z = ∑ z ∈ outlets π W, t z := by
  have he := outlet_balance g (signed_sub hs.1 ht.1)
    (by rw [net_sub,hs.2.1,ht.2.1,sub_zero])
    (fun z hz => by rw [Pi.sub_apply,hs.2.2 z hz,ht.2.2 z hz,sub_self])
  simpa [sum_sub_distrib,sub_eq_zero] using he

theorem outlet_sphere (g : Grounded π W) (hr : Signed π r)
    (hp : net (projected π W r p) = 0) (ht : Feasible π W r t) (q : C → ℝ)
    {b : ℝ} (h₀ : 0 ≤ b)
    (hb : (∑ z ∈ outlets π W, W z) * effort π W (t-projected π W r q) ≤ b^2) :
    ∑ z ∈ outlets π W, |2 * projected π W r p z - t z - projected π W r q z| ≤ b := by
  have hh := outlet_l1 g (projected π W r p + projected π W r p - t - projected π W r q)
  rw [sphere g hr hp ht q] at hh
  apply (sq_le_sq₀ (sum_nonneg (fun _ _ => abs_nonneg _)) h₀).mp
  simpa only [Pi.sub_apply,Pi.add_apply,two_mul] using hh.trans hb

end Kasumi.Simplex

#print axioms Kasumi.Simplex.mem_outlets
#print axioms Kasumi.Simplex.budget_sum
#print axioms Kasumi.Simplex.outlet_l1
#print axioms Kasumi.Simplex.outlet_balance
#print axioms Kasumi.Simplex.common_discharge
#print axioms Kasumi.Simplex.outlet_sphere
