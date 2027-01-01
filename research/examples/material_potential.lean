import material_support
import ImpactSolidLaw
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Physical first variation of the proposed stored energy. The cube
root of the Jacobian is differentiated without assuming its regularity. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Set Filter
open scoped Topology

def plusPiola (k p : ℝ) (F : Mat) (j : ℝ) : Mat :=
  fun i l => k*(1+2*excess F j/3)*(2*F i l - 2/j*Kasumi.Impact.Solid.cofactor F i l) -
    p/j^6*Kasumi.Impact.Solid.cofactor F i l

theorem plus_contract (k p : ℝ) (F : Mat) (j : ℝ) (H : Mat) :
    contract (plusPiola k p F j) H =
      supportLinear k p F j H (contract (Kasumi.Impact.Solid.cofactor F) H) := by
  simp only [contract,plusPiola,supportLinear,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

theorem cube_rate {j : ℝ → ℝ} {t V : ℝ}
    (hj : 0 < j t) (hd : HasDerivAt (fun s => (j s)^3) V t) :
    HasDerivAt j (V/(3*(j t)^2)) t := by
  have ho : Odd 3 := by decide
  have hc : ContinuousAt j t := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (ho.pow_lt_pow.mpr ha))]
        with x hx using ho.pow_lt_pow.mp hx
    · intro a ha
      filter_upwards [hd.continuousAt.eventually (gt_mem_nhds (ho.pow_lt_pow.mpr ha))]
        with x hx using ho.pow_lt_pow.mp hx
  let g := fun s => (j s)^2 + j s*j t + (j t)^2
  have hg : ContinuousAt g t :=
    ((hc.pow 2).add (hc.mul continuousAt_const)).add continuousAt_const
  have hs : g t = 3*(j t)^2 := by unfold g; ring
  have hn : g t ≠ 0 := by rw [hs]; positivity
  rw [hasDerivAt_iff_tendsto_slope,← hs]
  apply ((hasDerivAt_iff_tendsto_slope.mp hd).div
    (hg.tendsto.mono_left nhdsWithin_le_nhds) hn).congr'
  filter_upwards [(hg.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with s h
  simp only [Pi.div_apply,slope_def_field]
  rw [div_right_comm,show j s ^ 3 - j t ^ 3 = (j s - j t)*g s by unfold g; ring,
    mul_div_cancel_right₀ _ h]

theorem plus_rate {F : ℝ → Mat} {j : ℝ → ℝ} {t : ℝ} {B : Mat}
    (k p : ℝ) (hf : ∀ i l, HasDerivAt (fun s => F s i l) (B i l) t)
    (hj : 0 < j t) (he : ∀ s, (j s)^3 = jac (F s)) :
    HasDerivAt (fun s => lifted k p (F s) (j s)) (contract (plusPiola k p (F t) (j t)) B) t := by
  let V := contract (Kasumi.Impact.Solid.cofactor (F t)) B
  have hd : HasDerivAt (fun s => (j s)^3) V t := by
    simp only [he]
    exact Kasumi.Impact.Solid.cofactor_rate F t B hf
  have hn : HasDerivAt (fun s => contract (F s) (F s)) (2*contract (F t) B) t := by
    refine (HasDerivAt.sum (u := Finset.univ) fun i _ => HasDerivAt.sum
      (u := Finset.univ) fun l _ => (hf i l).mul (hf i l)).congr_deriv ?_
    simp only [contract,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hi : HasDerivAt (fun s => excess (F s) (j s)) (2*contract (F t) B - 2/(j t)*V) t := by
    refine (hn.sub (((cube_rate hj hd).pow 2).const_mul 3)).congr_deriv ?_
    field_simp
    ring
  rw [plus_contract]
  refine ((((hi.add ((hi.pow 2).div_const 3)).const_mul k)).add
    ((hasDerivAt_const t p).div hd (pow_ne_zero 3 hj.ne'))).congr_deriv ?_
  unfold supportLinear V
  field_simp
  ring

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.plus_contract
#print axioms Kasumi.FreeBoundary.Material.cube_rate
#print axioms Kasumi.FreeBoundary.Material.plus_rate
