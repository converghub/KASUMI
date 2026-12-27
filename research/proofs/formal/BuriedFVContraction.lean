import BuriedFVMetric

/-! Backward and continuous contraction from the graph Dirichlet form. No trial velocity or trial temperature ansatz is used. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

open PhaseDrag
variable {a : Range} {h t : ℝ} {k : I → I → ℝ} {u v : I → ℝ}

theorem back_norm (hh : 0 ≤ h) (hk : Law k)
    (he : ∀ i, weight a i*(u i - v i) = h*(-lap k u i)) :
    norm2 a u ≤ norm2 a v := by
  have hs : norm2 a u + 2*h*diss k u ≤ norm2 a v := by
    rw [norm2,norm2,diss,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_nonneg (weight_pos a i).le (sq_nonneg (u i-v i)),
      congrArg (fun r => u i*r) (he i)]
  linarith only [hs,mul_nonneg hh (dissipative hk u)]

theorem back_unique (hh : 0 ≤ h) (hk : Law k)
    (he : ∀ i, weight a i*(u i-v i) = h*(-(lap k u i-lap k v i))) : u=v := by
  apply zero_norm (a:=a)
  have hz (i : I) : weight a i*((u-v) i-(0 : I → ℝ) i) = h*(-lap k (u-v) i) := by
    rw [lap_diff,Pi.zero_apply,sub_zero]
    exact he i
  have hw : norm2 a 0 = 0 := by simp [norm2]
  exact (back_norm hh hk hz).trans_eq hw

variable {f : ℝ → I → ℝ} {K : ℝ → I → I → ℝ}

theorem dissipation
    (he : ∀ i, HasDerivAt (fun r => f r i) (-lap k (f t) i / weight a i) t) :
    HasDerivAt (fun r => -norm2 a (f r)) (2*diss k (f t)) t := by
  have hd (i : I) :
      HasDerivAt (fun r => weight a i*(f r i)^2) (-(2*(f t i*lap k (f t) i))) t := by
    convert ((he i).pow 2).const_mul (weight a i) using 1
    have hw := weight_pos a i
    norm_num
    field_simp
    ring
  simpa only [norm2,diss,sum_neg_distrib,←mul_sum,neg_neg] using
    (HasDerivAt.sum (u:=univ) (fun i _ => hd i)).neg

theorem ode_norm (ht : 0 ≤ t) (hk : ∀ s ∈ Icc 0 t, Law (K s))
    (he : ∀ s ∈ Icc 0 t, ∀ i, HasDerivAt (fun r => f r i)
      (-lap (K s) (f s) i / weight a i) s) :
    norm2 a (f t) ≤ norm2 a (f 0) :=
  neg_le_neg_iff.mp (PhaseODE.ordered (f:=fun r => -norm2 a (f r))
    (r:=fun r => 2*diss (K r) (f r)) ht
    (fun s hs => dissipation (he s hs)) fun s hs =>
      mul_nonneg (by norm_num) (dissipative (hk s hs) _))

theorem ode_unique {g : ℝ → I → ℝ} (ht : 0 ≤ t) (hk : Law k) (hf : f 0 = g 0)
    (he : ∀ s ∈ Icc 0 t, ∀ i, HasDerivAt (fun r => f r i-g r i)
      (-(lap k (f s) i-lap k (g s) i) / weight a i) s) :
    f t=g t := by
  have hx := ode_norm (f:=fun r => f r-g r) (a:=a) (K:=fun _ => k) ht
    (fun _ _ => hk) (by intro s hs i; rw [lap_diff]; exact he s hs i)
  apply zero_norm (a:=a)
  exact hx.trans_eq (by simp [norm2,hf])

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.back_norm
#print axioms Kasumi.BuriedFV.back_unique
#print axioms Kasumi.BuriedFV.dissipation
#print axioms Kasumi.BuriedFV.ode_norm
#print axioms Kasumi.BuriedFV.ode_unique
