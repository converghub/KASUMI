import medium_acc_bulk_laws
import medium_acc_state

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Reaction Wave Filter
open scoped Topology

theorem stream_entropy {t r K : ℝ} (ht : 0 < t) (hr : 0 < r) (hk : 0 < K)
    (v w : ℝ) :
    StiffPhase.s pistonGas (NormalTrace.localState normal (gasState t r v K w)) =
      Real.log (K/2) := by
  have h : 0 < t ∧ 0 < r ∧ 0 < K := ⟨ht,hr,hk⟩
  simp only [StiffPhase.s,pistonGas,NormalTrace.localState,gasState,dif_pos h,
    Jump.Gas.s,one_mul]
  rw [show t^4*K*r^2/2 = K/2*(t^2*r)^2 by ring,Real.log_mul (by positivity)
    (by positivity),Real.log_pow]
  norm_num

theorem stream_values {t r K : ℝ} (ht : 0 < t) (hr : 0 < r) (hk : 0 < K)
    (v w : ℝ) (k : Law) :
    let a := gasState t r v K w
    amount k a = content k K (t^2*r) (t*v) w ∧
    flux k 0 a = xCurrent k K (t^2*r) (t*v) w ∧
    flux k 2 a = zCurrent k K (t^2*r) ∧ a.v 1 = w := by
  have h : 0 < t ∧ 0 < r ∧ 0 < K := ⟨ht,hr,hk⟩
  have hm : amount k (gasState t r v K w) = content k K (t^2*r) (t*v) w := by
    cases k with
    | energy =>
      norm_num [amount,content,gasState,dif_pos h,FrontHeat.E,FrontHeat.U,pistonGas,
        Fin.sum_univ_three,show (![t*v,w,0] : Fin 3 → ℝ) 2 = 0 from rfl]
      ring
    | entropy =>
      rw [amount,stream_entropy ht hr hk v w]
      simp only [content,gasState,dif_pos h]
    | _ => simp only [amount,content,gasState,dif_pos h]
  refine ⟨hm,?_⟩
  simp only [flux,hm]
  simp only [gasState,dif_pos h,
    show (![t*v,w,0] : Fin 3 → ℝ) 2 = 0 from rfl,
    show (![t*v,w,0] : Fin 3 → ℝ) 1 = w from rfl,
    show (![t*v,w,0] : Fin 3 → ℝ) 0 = t*v from rfl,zero_mul,zero_add]
  have he : t^4*K*r^2/2 = K*(t^2*r)^2/2 := by ring
  cases k <;> simp [pressureTerm,FrontHeat.p,pistonGas,he,xCurrent,zCurrent,
    show (![t*v,w,0] : Fin 3 → ℝ) 2 = 0 from rfl]

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.stream_entropy
#print axioms Kasumi.FreeBoundary.Medium.Driven.stream_values
