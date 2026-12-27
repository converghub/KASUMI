import SimplexGraph

/-! The pressure solve has a unique solution whenever every cell can
reach an outlet along free faces. Its correction is the unique closest
balanced rate vector in the inverse-weight norm, with fixed faces held. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} [Fintype C] [DecidableEq C] {π : Pairs C I}
  {W r t : Occurrence C I → ℝ} {p q : C → ℝ}

omit [Fintype I] [Fintype C] in
theorem correction_add (π : Pairs C I) (W : Occurrence C I → ℝ) (p q : C → ℝ) :
    correction π W (p+q) = correction π W p + correction π W q := by
  funext z
  simp only [correction,jumps,Pi.add_apply]
  split <;> ring

omit [Fintype I] [Fintype C] in
theorem correction_scale (π : Pairs C I) (W : Occurrence C I → ℝ) (p : C → ℝ) (s : ℝ) :
    correction π W (s • p) = s • correction π W p := by
  funext z
  simp only [correction,jumps,Pi.smul_apply,smul_eq_mul]
  split <;> ring

def graphMap (π : Pairs C I) (W : Occurrence C I → ℝ) : (C → ℝ) →ₗ[ℝ] (C → ℝ) where
  toFun p := net (correction π W p)
  map_add' p q := by
    rw [correction_add]
    exact funext fun c => incidence_add (localRates (correction π W p) c)
      (localRates (correction π W q) c)
  map_smul' s p := by
    rw [correction_scale]
    funext c
    simp only [net,incidence,localRates,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      ← mul_sum,mul_add]

theorem graph_injective (g : Grounded π W) : Function.Injective (graphMap π W) := by
  intro p q h
  apply sub_eq_zero.mp
  exact graph_kernel g (p := p-q) (show graphMap π W (p-q) = 0 by rw [map_sub,h,sub_self])

omit [Fintype C] in
theorem residual_eq (π : Pairs C I) (W r : Occurrence C I → ℝ) (p : C → ℝ) :
    net (projected π W r p) = 0 ↔ graphMap π W p = net r := by
  rw [projected,net_sub,sub_eq_zero,eq_comm]
  rfl

theorem project_exists (g : Grounded π W) (r : Occurrence C I → ℝ) :
    ∃! p, net (projected π W r p) = 0 := by
  have hi := graph_injective g
  obtain ⟨p,hp⟩ := (LinearMap.injective_iff_surjective (f := graphMap π W)).mp hi (net r)
  exact ⟨p,(residual_eq _ _ _ _).mpr hp,fun q hq => hi (((residual_eq _ _ _ _).mp hq).trans hp.symm)⟩

def effort (π : Pairs C I) (W r : Occurrence C I → ℝ) :=
  (∑ z, edgeWeight π z * r z ^ 2 / W z) / 2

def Feasible (π : Pairs C I) (W r t : Occurrence C I → ℝ) :=
  Signed π t ∧ net t = 0 ∧ (∀ z, W z = 0 → t z = r z)

omit [Fintype C] in
theorem projected_feasible (g : Grounded π W) (hr : Signed π r)
    (hp : net (projected π W r p) = 0) : Feasible π W r (projected π W r p) :=
  ⟨projected_signed g hr p,hp,fun _ hz => projected_fixed π p r hz⟩

theorem pythagoras (g : Grounded π W) (hr : Signed π r)
    (hp : net (projected π W r p) = 0) (ht : Feasible π W r t) :
    effort π W (t-r) =
      effort π W (projected π W r p - r) + effort π W (t - projected π W r p) := by
  let s := projected π W r p
  have h := projected_feasible g hr hp
  have he : ∑ z, edgeWeight π z * jumps π p z * (t-s) z = 0 := by
    rw [graph_adjoint (signed_sub ht.1 h.1),net_sub,ht.2.1,h.2.1,sub_self]
    simp
  have hsplit (z : Occurrence C I) :
      edgeWeight π z * (t-r) z ^ 2 / W z = edgeWeight π z * (s-r) z ^ 2 / W z +
      edgeWeight π z * (t-s) z ^ 2 / W z - 2 * (edgeWeight π z * jumps π p z * (t-s) z) := by
    by_cases hw : W z = 0
    · simp [hw,show s z = r z from h.2.2 z hw,ht.2.2 z hw]
    simp only [s,projected,correction,Pi.sub_apply]
    field_simp
    ring
  unfold effort
  simp only [hsplit,sum_sub_distrib,sum_add_distrib,← mul_sum,he,mul_zero,sub_zero,add_div]
  rfl

theorem no_free_change (g : Grounded π W) (ht : Feasible π W r t)
    {s : Occurrence C I → ℝ} (hs : Feasible π W r s) (he : effort π W (t-s) ≤ 0) :
    t = s := by
  have hnn (z : Occurrence C I) (_ : z ∈ univ) : 0 ≤ edgeWeight π z * (t-s) z ^ 2 / W z :=
    div_nonneg (mul_nonneg (edgeWeight_pos π z).le (sq_nonneg _)) (g.nonnegative z)
  unfold effort at he
  rw [div_le_iff₀ (by norm_num),zero_mul] at he
  have hz := (sum_eq_zero_iff_of_nonneg hnn).mp (he.antisymm (sum_nonneg hnn))
  funext z
  rcases (g.nonnegative z).eq_or_lt with hw | hw
  · rw [ht.2.2 z hw.symm,hs.2.2 z hw.symm]
  have hn := (div_eq_zero_iff.mp (hz z (mem_univ z))).resolve_right hw.ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero_iff_left (edgeWeight_pos π z).ne').mp hn))

theorem closest_projection (g : Grounded π W) (hr : Signed π r)
    (hp : net (projected π W r p) = 0) (ht : Feasible π W r t) :
    effort π W (projected π W r p - r) ≤ effort π W (t-r) ∧
      (effort π W (t-r) ≤ effort π W (projected π W r p - r) ↔ t = projected π W r p) := by
  have hn : 0 ≤ effort π W (t-projected π W r p) :=
    div_nonneg (sum_nonneg (fun z _ => div_nonneg
      (mul_nonneg (edgeWeight_pos _ _).le (sq_nonneg _)) (g.nonnegative z))) (by norm_num)
  obtain h := pythagoras g hr hp ht
  refine ⟨by linarith,fun he => no_free_change g ht (projected_feasible g hr hp) (by linarith),?_⟩
  rintro rfl
  exact le_rfl

end Kasumi.Simplex

#print axioms Kasumi.Simplex.correction_add
#print axioms Kasumi.Simplex.correction_scale
#print axioms Kasumi.Simplex.graph_injective
#print axioms Kasumi.Simplex.residual_eq
#print axioms Kasumi.Simplex.project_exists
#print axioms Kasumi.Simplex.projected_feasible
#print axioms Kasumi.Simplex.pythagoras
#print axioms Kasumi.Simplex.no_free_change
#print axioms Kasumi.Simplex.closest_projection
