import FanPrimitive
import FanBudget

/-! The complete second moment contains the compressed, inlet, guard and ambient integrals. The initial correction cancels the crossing time carried by the kinetic energy at t=0. -/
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

def second (a : Range) (p t : ℝ) :=
  load a*reserve a+edge t-4*log (span t)*pressureVolume a p t+
    2*(p+1)*(Ψ (span t)-Ψ 1)

theorem seed_scale (a : Range) (p : ℝ) :
    load a*seed a p = load a*reserve a+4*jump p*(p-1)*(Ψ (start a)-Ψ 1) := by
  have hl : 0 < load a := div_pos (mul_pos (by norm_num) (guard_pos a)) (by norm_num)
  rw [seed,mul_add,mul_div_cancel₀ _ hl.ne']

include h
theorem core_balance (t : ℝ) :
    compressed p*cold a p (postT p) t=compressed p*seed a p-4*p*log (span t) := by
  have hv : compressed p*postT p=p := mul_div_cancel₀ p (rho_post (strong h)).ne'
  unfold cold
  linear_combination -4*log (span t)*hv

include ht hr
theorem inlet_squared :
    slipIntegral r t (inlet h α r) (core a p t) (meet a p t) 2 =
      (meet a p t-core a p t)*(upstream p*seed a p-4*log (span t)) := by
  have hs : 0 ≤ cold a p (preT p) t :=
    (show (0:ℝ) ≤ 2 by norm_num).trans (cold_floor h ht (preT_pos h) (preT_bound h))
  simp only [slipIntegral,term,inlet,still,lift,Buried.inlet,Buried.quiet,mul_pow,hr,one_mul,
    sq_sqrt hs,integral_const,smul_eq_mul]
  have hv : upstream p*preT p=1 := mul_div_cancel₀ 1 (rho_pre (strong h)).ne'
  unfold cold
  linear_combination -4*log (span t)*(meet a p t-core a p t)*hv

theorem buffer_squared :
    slipIntegral r t (buffer a p α r) (meet a p t) (outer t) 2 =
      (outer t-meet a p t)*(guard a*seed a p-4*log (span t)) := by
  have hs : 0 ≤ cold a p (1/guard a) t :=
    (show (0:ℝ) ≤ 2 by norm_num).trans (cold_floor h ht (θ_guard a) (guard_bound a))
  simp only [slipIntegral,term,buffer,still,lift,Buried.buffer,Buried.quiet,mul_pow,hr,one_mul,
    sq_sqrt hs,integral_const,smul_eq_mul]
  have hv : guard a*(1/guard a)=1 := mul_div_cancel₀ 1 (guard_pos a).ne'
  unfold cold
  linear_combination -4*log (span t)*(outer t-meet a p t)*hv

omit h in
theorem edge_squared :
    slipIntegral r t (outerLayer r) (outer t) 2 2=edge t := by
  have hs : 0 ≤ edge t := by linarith only [(edge_bound ht).1]
  simp only [slipIntegral,term,outerLayer,lift,Buried.ambient,mul_pow,hr,one_mul,
    sq_sqrt hs,integral_const,smul_eq_mul]
  rw [show 2-outer t=span t by unfold outer span;ring,←mul_assoc,span_reciprocal ht.1,one_mul]

theorem actual_second : moment h α r t 2=second a p t := by
  rw [moment,core_squared h ht α r hr,inlet_squared h ht α r hr,buffer_squared h ht α r hr,
    edge_squared ht r hr,second,pressureVolume]
  linear_combination core a p t*core_balance h t+seed a p*Buried.junction h t+
    seed_scale a p-4*log (span t)*(Buried.inside h t).2+
    2*(Ψ (span t)-Ψ 1)*jump_id h

end Kasumi.Fan
#print axioms Kasumi.Fan.seed_scale
#print axioms Kasumi.Fan.core_balance
#print axioms Kasumi.Fan.inlet_squared
#print axioms Kasumi.Fan.buffer_squared
#print axioms Kasumi.Fan.edge_squared
#print axioms Kasumi.Fan.actual_second
