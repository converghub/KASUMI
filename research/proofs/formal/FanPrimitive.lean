import FanSplit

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
open intervalIntegral
open Buried (Gauge Train testSum measured transform)
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

theorem Ψ_change {x : ℝ} (hx : 0 < x) : HasDerivAt Ψ (log x) x := by
  convert (((hasDerivAt_id' x).mul ((hasDerivAt_id' x).log hx.ne')).sub
    (hasDerivAt_id' x)) using 1
  field_simp

def corePrimitive (a : Range) (p t u : ℝ) :=
  compressed p*u*cold a p (postT p) t+
    4*jump p*(p-1)*Ψ (mark a p u)

include h
theorem core_derivative (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (corePrimitive a p t) (compressed p*hot a p t u) u := by
  have hp := sub_pos.mpr (strong h)
  have he : 0 < mark a p u := by linarith only [mark_pos h hu]
  have hm : HasDerivAt (mark a p) (compressed p*1/(p-1)) u :=
    (((hasDerivAt_id' u).const_mul (compressed p)).div_const (p-1)).const_add (start a)
  have hg := (Ψ_change he).comp u hm
  convert ((((hasDerivAt_id' u).const_mul (compressed p)).mul_const (cold a p (postT p) t)).add
    (hg.const_mul (4*jump p*(p-1)))) using 1
  unfold hot
  field_simp
  ring

include ht hr
theorem core_squared :
    slipIntegral r t (middle h α r) 0 (core a p t) 2 =
      compressed p*core a p t*cold a p (postT p) t+
        4*jump p*(p-1)*(Ψ (span t)-Ψ (start a)) := by
  have l := core_local_all h ht α r hr
  have he (x : ℝ) (hx : x ∈ uIcc 0 (core a p t)) : HasDerivAt (corePrimitive a p t)
      (term (middle h α r) t (r*x) 2) x := by
    rw [uIcc_of_le (Buried.partition h ht).1.le] at hx
    have hs : r*(r*x)=x := by rw [←mul_assoc,←sq,hr,one_mul]
    have hp : 0 ≤ hot a p t x := by linarith only [hot_floor h ht hx.1]
    simp only [term,middle,lift,Buried.middle,Buried.quiet,mul_pow,hr,hs,one_mul,sq_sqrt hp]
    exact core_derivative h t hx.1
  rw [slipIntegral,integral_eq_sub_of_hasDerivAt he (term_ct r l 2).intervalIntegrable]
  simp only [corePrimitive,mark_shock h]
  simp [mark]
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.Ψ_change
#print axioms Kasumi.Fan.core_derivative
#print axioms Kasumi.Fan.core_squared
