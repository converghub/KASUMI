import ImpactPortTrial

/-! Matched outflow for a drag mode with a midpoint error in two shear layers. The uniform positive temperature reserve covers every grid. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

def drain (u κ ν k t : ℝ) := 2*(decay u 0 t)^2 + κ*(2*ν-k*t)
def bias (κ ν k t : ℝ) := κ*(2*ν*t-k*t^2/2)
def volume (u κ ν k t : ℝ) := u^2 - (decay u 0 t)^2 + bias κ ν k t
def reserve (u κ ν T : ℝ) := T*(2*u^2+κ*(2*ν))

theorem slope (u κ ν k t : ℝ) : HasDerivAt (volume u κ ν k) (drain u κ ν k t) t := by
  have hd := (((hasDerivAt_id' t).const_sub (0:ℝ)).exp.const_mul u).pow 2
  have hs := (((hasDerivAt_id' t).const_mul (2*ν)).sub
    ((((hasDerivAt_id' t).pow 2).const_mul k).div_const 2)).const_mul κ
  convert (hd.const_sub (u^2)).add hs using 1
  unfold drain decay
  ring

theorem empty (u κ ν k : ℝ) : volume u κ ν k 0 = 0 := by
  simp [volume,bias,Relax.initial_decay]

theorem square_decay (u t : ℝ) : decay u 0 t ^ 2 = u^2 * Real.exp (-2*t) := by
  rw [Relax.decay,mul_pow,zero_sub,←Real.exp_nat_mul]
  norm_num

theorem rate_cap (hu : 0 < u) (hc : 0 ≤ κ) (hk : 0 ≤ k) (ht : 0 ≤ x) (ν : ℝ) :
    drain u κ ν k x ≤ 2*u^2+κ*(2*ν) := by
  have hd := sq_le_sq.mpr ((Relax.decay_bound hu ht).trans (le_abs_self _))
  unfold drain
  linarith only [hd,mul_nonneg hc (mul_nonneg hk ht)]

theorem volume_cap (u : ℝ) (hc : 0 ≤ κ) (hν : 0 ≤ ν) (hk : 0 ≤ k) (ht : x ∈ Icc 0 T) :
    volume u κ ν k x ≤ reserve u κ ν T := by
  have hd := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2*x)) (sq_nonneg u)
  rw [volume,square_decay,bias,reserve]
  linarith only [hd,mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ 2*u^2+κ*(2*ν)),
    mul_nonneg hc (mul_nonneg hk (sq_nonneg x))]

theorem funded (hu : 0 < u) (hc : 0 ≤ κ) (hν : 0 ≤ ν) (hk : 0 ≤ k) (hh : 0 < h)
    (hT : grid 0 h n = T) :
    Ready (drain u κ ν k) (reserve u κ ν T) h n := by
  intro i hi
  unfold accumulated
  calc
    _ ≤ ∑ _j ∈ Finset.range i, h * (2*u^2+κ*(2*ν)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (rate_cap hu hc hk (Relax.grid_order 0 hh _) ν) hh.le
    _ = (i:ℝ)*h*(2*u^2+κ*(2*ν)) := by simp [mul_assoc]
    _ ≤ _ := by
      rw [reserve,←hT,Relax.grid,zero_add]
      gcongr

theorem funded_semi (hu : 0 < u) (hc : 0 ≤ κ) (hν : 0 ≤ ν) (hk : 0 ≤ k) (T : ℝ) :
    Semi gas (operator (drain u κ ν k))
      (curve (volume u κ ν k) u (reserve u κ ν T)) 0 T := by
  exact semidiscrete hu (by unfold drain Relax.decay; fun_prop)
    (fun t _ => slope u κ ν k t) (fun _ ht => volume_cap u hc hν hk ht)

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.slope
#print axioms Kasumi.Impact.Port.empty
#print axioms Kasumi.Impact.Port.square_decay
#print axioms Kasumi.Impact.Port.rate_cap
#print axioms Kasumi.Impact.Port.volume_cap
#print axioms Kasumi.Impact.Port.funded
#print axioms Kasumi.Impact.Port.funded_semi
