import FanOperator

/-! Graph dissipation with geometric cooling. It applies to arbitrary competing temperatures and velocities without fixing a constitutive coefficient in advance. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

open PhaseDrag (Law)
def Damped (a : Range) (c b : ℝ) (k : I → I → ℝ) (u v : Temp) :=
  ∀ i, weight a i*v i= -weight a i*c*u i-b*lap k u i

variable {c b : ℝ} {k : I → I → ℝ} {u v : Temp}

theorem norm_nonneg (a : Range) (u : Temp) : 0 ≤ norm2 a u :=
  sum_nonneg fun i _ => mul_nonneg (weight_pos a i).le (sq_nonneg _)

theorem null_norm (h : norm2 a u ≤ 0) : u=0 :=
  BuriedFV.zero_norm (a:=a) (by simpa using h : norm2 a (u-0) ≤ 0)

theorem damped_dot (h : Damped a c b k u v) :
    (∑ i, weight a i*u i*v i) = -c*norm2 a u-b*diss k u := by
  rw [norm2,diss,mul_sum,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  linear_combination u i*h i

theorem damped_only_zero (h : Damped a c b k u u) (hc : 0 ≤ c) (hb : 0 ≤ b) (hk : Law k) :
    u=0 := by
  have he := damped_dot h
  simp only [mul_assoc,←pow_two] at he
  change norm2 a u= -c*norm2 a u-b*diss k u at he
  apply null_norm (a:=a)
  linarith only [he,mul_nonneg hc (norm_nonneg a u),mul_nonneg hb (BuriedFV.dissipative hk u)]

variable {f : ℝ → Temp}
theorem damped_deriv (h : Damped a c b k (f t) v)
    (hd : ∀ i, HasDerivAt (fun s => f s i) (v i) t) :
    HasDerivAt (fun s => -norm2 a (f s)) (2*(c*norm2 a (f t)+b*diss k (f t))) t := by
  have he (i : I) : HasDerivAt (fun s => weight a i*(f s i)^2)
      (2*(weight a i*f t i*v i)) t := by
    convert ((hd i).pow 2).const_mul (weight a i) using 1
    norm_num
    ring
  convert (HasDerivAt.sum (u:=univ) fun i _ => he i).neg using 1
  rw [←mul_sum,damped_dot h]
  ring

theorem damped_unique {c b : ℝ → ℝ} {K : ℝ → I → I → ℝ}
    (ht : 0 ≤ t) (h₀ : f 0=0)
    (hs : ∀ r ∈ Icc 0 t, 0 ≤ c r ∧ 0 ≤ b r ∧ Law (K r) ∧ ∃ v,
      Damped a (c r) (b r) (K r) (f r) v ∧ ∀ i, HasDerivAt (fun s => f s i) (v i) r) :
    f t=0 := by
  have he := PhaseODE.ordered (f:=fun r => -norm2 a (f r))
    (r:=fun r => 2*(c r*norm2 a (f r)+b r*diss (K r) (f r))) ht
    (by
      intro r hr
      obtain ⟨_,_,_,v,hv,hd⟩ := hs r hr
      exact damped_deriv hv hd)
    (by
      intro r hr
      obtain ⟨hc,hb,hk,_⟩ := hs r hr
      exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hc (norm_nonneg _ _))
        (mul_nonneg hb (BuriedFV.dissipative hk _))))
  apply null_norm (a:=a)
  simpa [norm2,h₀] using (neg_le_neg_iff.mp he)

theorem thermal_difference (a : Range) (t : ℝ) (T U : Temp) :
    Damped a (thin t) (span t) Buried.mix (T-U) (cooling a t T-cooling a t U) := by
  intro i
  rw [Pi.sub_apply,Pi.sub_apply,BuriedFV.lap_diff,cooling,cooling]
  have h := weight_pos a i
  field_simp
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.norm_nonneg
#print axioms Kasumi.Fan.null_norm
#print axioms Kasumi.Fan.damped_dot
#print axioms Kasumi.Fan.damped_only_zero
#print axioms Kasumi.Fan.damped_deriv
#print axioms Kasumi.Fan.damped_unique
#print axioms Kasumi.Fan.thermal_difference
