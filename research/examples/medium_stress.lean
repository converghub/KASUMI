import medium_map
import medium_integral

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Material.Sweep (root root_cube root_positive)
open Impact.Solid (cofactor)

theorem cube_regular {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 root x := by
  have hs : ContDiffAt ℝ 1 (fun z : ℝ => z ^ ((↑(3:ℕ) : ℝ)⁻¹)) x :=
    Real.contDiffAt_rpow_const_of_ne hx.ne'
  apply hs.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with z hz
  have h : 0 < z := hz
  apply (pow_left_inj₀ (root_positive h).le (Real.rpow_nonneg h.le _) (by decide : (3:ℕ) ≠ 0)).mp
  exact (root_cube z).trans (Real.rpow_inv_natCast_pow h.le (by decide : (3:ℕ) ≠ 0)).symm

variable (L : Kernel H) (k p : ℝ)

def density (q : H) (x : Vec) :=
  quartic k p (matrix L q x) (root (vol L q x)) + p * vol L q x

def piola (q : H) (x : Vec) :=
  quarticPiola k p (matrix L q x) (root (vol L q x)) + p • cofactor (matrix L q x)

def reaction (q : H) (x : Vec) : H :=
  ∑ i, ∑ j, (piola L k p q x i j) • basis L x i j

theorem reaction_work (q v : H) (x : Vec) :
    ⟪reaction L k p q x,v⟫ = contract (piola L k p q x) (spatial (displ L v) x) := by
  simp only [grad_displ,contract,reaction,sum_inner,real_inner_smul_left,grad]

theorem density_rate {q : ℝ → H} {t : ℝ} {v : H} (hq : HasDerivAt q v t)
    {x : Vec} (hx : 0 < vol L (q t) x) :
    HasDerivAt (fun s => density L k p (q s) x) ⟪reaction L k p (q t) x,v⟫ t := by
  rw [reaction_work,grad_displ]
  have hw := quartic_rate (F := fun s => matrix L (q s) x)
    (j := fun s => root (vol L (q s) x)) k p (grad_rate L hq x) (root_positive hx)
    (fun s => root_cube (vol L (q s) x))
  have hj := Impact.Solid.cofactor_rate (fun s => matrix L (q s) x) t _ (grad_rate L hq x)
  refine (hw.add (hj.const_mul p)).congr_deriv ?_
  simp only [contract,piola,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]

theorem smooth_cof (i j : Axis) :
    ContDiff ℝ 1 (fun z : H × Vec => cofactor (matrix L z.1 z.2) i j) := by
  have hf := smooth_matrix L
  fin_cases i <;> fin_cases j <;> simp [cofactor,Matrix.adjugate_fin_three] <;>
    repeat' first | exact hf _ _ | apply ContDiff.neg | apply ContDiff.add |
      apply ContDiff.sub | apply ContDiff.mul

variable {L} {z : H × Vec}

theorem smooth_inner (L : Kernel H) :
    ContDiff ℝ 1 (fun z : H × Vec => contract (matrix L z.1 z.2) (matrix L z.1 z.2)) := by
  unfold contract
  exact ContDiff.sum (fun i _ => ContDiff.sum (fun j _ =>
    (smooth_matrix L i j).mul (smooth_matrix L i j)))

theorem smooth_reaction (hz : 0 < vol L z.1 z.2) :
    ContDiffAt ℝ 1 (Function.uncurry (reaction L k p)) z := by
  have hc (a : ℝ) : ContDiffAt ℝ 1 (fun _ : H × Vec => a) z := contDiffAt_const
  have h := (smooth_inner L).contDiffAt (x := z)
  have hr := (cube_regular hz).comp z (smooth_vol L).contDiffAt
  have hj := root_positive hz
  have hs : ContDiffAt ℝ 1 (fun w : H × Vec => 2*contract (matrix L w.1 w.2)
      (matrix L w.1 w.2)/3 - root (vol L w.1 w.2)^2) z :=
    (((hc 2).mul h).div (hc 3) (by norm_num)).sub (hr.pow 2)
  have hv := ((hc 2).mul h).div ((hc 3).mul hr) (mul_ne_zero (by norm_num) hj.ne')
  have hp := (hc p).div (hr.pow 6) (pow_ne_zero _ hj.ne')
  change ContDiffAt ℝ 1 (fun w : H × Vec =>
    ∑ i, ∑ j, piola L k p w.1 w.2 i j • basis L w.2 i j) z
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have hd := (smooth_cof L i j).contDiffAt (x:=z)
  exact ((((hc k).mul ((((hc 2).mul hs).mul (smooth_matrix L i j).contDiffAt).sub
    (hv.mul hd))).sub (hp.mul hd)).add ((hc p).mul hd)).smul
    (((smooth_basis L i j).comp contDiff_snd).contDiffAt)

theorem smooth_density (hz : 0 < vol L z.1 z.2) :
    ContDiffAt ℝ 1 (Function.uncurry (density L k p)) z := by
  have hc (a : ℝ) : ContDiffAt ℝ 1 (fun _ : H × Vec => a) z := contDiffAt_const
  have h := (smooth_inner L).contDiffAt (x := z)
  have hv := (smooth_vol L).contDiffAt (x:=z)
  have hr := (cube_regular hz).comp z hv
  exact (((hc k).mul ((h.mul (h.sub ((hc 3).mul (hr.pow 2)))).div (hc 3) (by norm_num))).add
    ((hc p).div (hr.pow 3) (pow_ne_zero _ (root_positive hz).ne'))).add ((hc p).mul hv)

theorem density_nonnegative {q : H} {x : Vec} (hk : 0 ≤ k) (hp : 0 ≤ p)
    (hx : 0 < vol L q x) : 0 ≤ density L k p q x := by
  have he := excess_nonneg (F:=matrix L q x) (root_cube (vol L q x))
  have hh : 0 ≤ contract (matrix L q x) (matrix L q x) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  unfold density quartic
  rw [root_cube]
  positivity

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.cube_regular
#print axioms Kasumi.FreeBoundary.Medium.reaction_work
#print axioms Kasumi.FreeBoundary.Medium.density_rate
#print axioms Kasumi.FreeBoundary.Medium.smooth_cof
#print axioms Kasumi.FreeBoundary.Medium.smooth_inner
#print axioms Kasumi.FreeBoundary.Medium.smooth_reaction
#print axioms Kasumi.FreeBoundary.Medium.smooth_density
#print axioms Kasumi.FreeBoundary.Medium.density_nonnegative
