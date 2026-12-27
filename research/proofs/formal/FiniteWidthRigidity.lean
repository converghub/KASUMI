import FiniteWidthTransport

/-! Only the n+1 extremal pairs are needed to force the candidate modulo constants. The shorter pairs decide if it is feasible. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic

theorem top_agrees (hn : 1≤n) (hd : d∈Ioo (0:ℝ) 1) (hp : Lobe.admissible n p) :
    (rescale n d p).coeff (n+1)=(potential n (ratio d)).coeff (n+1) := by
  rw [←designed hd]
  simp only [rescale,coeff_C_mul,zoom_coeff,hp.2,(design_monic hn hd).2]

theorem one_shift (hb : Budget p (edge r) 1 1) : Whole p (edge r) := by
  intro x hx hy
  exact hb x _ hx (le_add_of_nonneg_right zero_le_one) hy (by linarith)

theorem rigid_at_nodes (hn : 1≤n) (hr : 0<r)
    (hw : p.natDegree≤n+1) (hc : p.coeff (n+1)=(potential n r).coeff (n+1))
    (hh : ∀ i≤n, |(jump p).eval (node n r i)|≤1) :
    jump p=jump (potential n r) := by
  have ha := jump_lower hw
  have hg : Rising n (node n r) := fun _ _ hi hj => node_inc hr hi hj
  rw [equation,eq_comm]
  apply sub_eq_zero.mp
  apply alternating_rigid hg ((natDegree_sub_le ..).trans (max_le (target_width n r) ha))
  · intro i hi
    rw [eval_sub,hit hn hr,mul_sub,sign_pair]
    exact sub_nonneg.mpr (signed_le i (hh i hi))
  rw [coeff_sub,←equation,jump_top hw,jump_top (potential_width n r),hc,sub_self]

theorem forced (hn : 1≤n) (hd : d∈Ioo (0:ℝ) 1) (hp : Lobe.admissible n p)
    (hh : Whole (rescale n d p) (edge (ratio d))) :
    jump (rescale n d p)=jump (rescale n d (design n d)) := by
  rw [designed hd]
  apply rigid_at_nodes hn (ratio_pos hd)
    ((natDegree_C_mul_le ..).trans (zoom_width hp.1 _)) (top_agrees hn hd hp)
  intro i hi
  have hx := node_inside hn (ratio_pos hd) hi
  rw [value_jump]
  exact hh _ hx.1 (add_le_add_right hx.2 _)

theorem unscaled (hd : d∈Ioo (0:ℝ) 1) (n : ℕ)
    (h : jump (rescale n d p)=jump (rescale n d q)) :
    ∃ c : ℝ, p=q+C c := by
  obtain ⟨c,hc⟩ := uniquely h
  have ha : sign n/amount n d≠0 := div_ne_zero
    (by rw [sign];positivity) (amount_pos hd n).ne'
  refine ⟨c/(sign n/amount n d),?_⟩
  apply Polynomial.funext
  intro x
  have he := congrArg (eval (x/d)) hc
  simp only [rescale,eval_mul,eval_C,eval_add,value_zoom,mul_div_cancel₀ _ hd.1.ne'] at he
  rw [eval_add,eval_C]
  apply mul_left_cancel₀ ha
  rw [mul_add,mul_div_cancel₀ _ ha]
  exact he

theorem rigid (hn : 1≤n) (hd : d∈Ioo (0:ℝ) 1) (hp : Lobe.admissible n p)
    (hb : Budget p 1 d (amount n d)) : ∃ c : ℝ, p=design n d+C c :=
  unscaled hd n (forced hn hd hp (one_shift ((rescale_budget hd n p).mp hb)))

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.top_agrees
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.one_shift
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.rigid_at_nodes
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.forced
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.unscaled
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.rigid
