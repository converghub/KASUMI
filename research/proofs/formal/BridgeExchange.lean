import BridgeModel

/-! All three thermal edges are active. The two incident on the gas carry
equal and opposite heat, while only the liquid and solid exchange momentum. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock PhaseDrag
attribute [local simp] last3

theorem theta_eq {s : Stream} {A z w : ℝ} (h : Bracket s.T A z w) (V t : ℝ) (x : X) :
    theta (cell (air s V t x) A z w) = ![s.T,hot A z w,cold A z w] := by
  have hh := h.positive.trans (h.bottom.trans h.top)
  funext i
  fin_cases i <;>
    norm_num [theta,temp,material,gas,liquid,solid,cell,air,Stream.T,state,massOf,
      keep,if_pos hh,if_pos h.positive,Fin.ext_iff,Matrix.cons_val]

theorem conduct_edge {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) :
    0 < |Δ/(4*δ)| ∧ |Δ/(4*δ)| * δ = Δ/4 := by
  have hp := div_pos hΔ (mul_pos (show (0:ℝ) < 4 by norm_num) hδ)
  rw [abs_of_pos hp]
  exact ⟨hp,by rw [← div_div,div_mul_cancel₀ _ hδ.ne']⟩

theorem conduct_balance {q : Q} (h₁ : theta q 0 < theta q 1) (h₂ : theta q 2 < theta q 0) :
    Law (conduct q) ∧ (∀ i j, i ≠ j → 0 < conduct q i j) ∧
    lap (conduct q) (theta q) =
      ![0,(theta q 1 - theta q 2)/2,-((theta q 1 - theta q 2)/2)] := by
  let a := |(theta q 1 - theta q 2)/(4*(theta q 1-theta q 0))|
  let b := |(theta q 1 - theta q 2)/(4*(theta q 0-theta q 2))|
  have hk : conduct q = ![![0,a,b],![a,0,1/4],![b,1/4,0]] := rfl
  have hp := sub_pos.mpr (h₂.trans h₁)
  obtain ⟨ha,ea⟩ : 0 < a ∧ a * (theta q 1 - theta q 0) = (theta q 1 - theta q 2)/4 :=
    conduct_edge hp (sub_pos.mpr h₁)
  obtain ⟨hb,eb⟩ : 0 < b ∧ b * (theta q 0 - theta q 2) = (theta q 1 - theta q 2)/4 :=
    conduct_edge hp (sub_pos.mpr h₂)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [hk,Matrix.cons_val,ha.le,hb.le]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [hk,Matrix.cons_val,Fin.ext_iff,ha,hb]
  · funext i
    fin_cases i <;> norm_num [lap,Fin.sum_univ_three,hk,Matrix.cons_val,
      show (⟨2,by decide⟩ : D) = 2 from rfl] <;>
      linarith only [ea,eb]

theorem exchange {s : Stream} {A z w : ℝ} (h : Bracket s.T A z w) (V t : ℝ) (x : X) :
    let q := cell (air s V t x) A z w
    Law (resistance A q) ∧ Law (conduct q) ∧ (∀ i j, i ≠ j → 0 < conduct q i j) ∧
    (lap (conduct q) (theta q) = ![0,A*z,-(A*z)]) ∧
    (force (vel q) (resistance A q) =
      ![0,fun a => tangent a * (gain z w*w),fun a => -(tangent a * (gain z w*w))]) ∧
    (PhaseDrag.heat (vel q) (resistance A q) = ![0,gain z w*w^2,gain z w*w^2]) := by
  intro q
  have hθ : theta q = ![s.T,hot A z w,cold A z w] := theta_eq h V t x
  have hgap : theta q 1 - theta q 2 = 2*A*z := by
    simp [hθ,hot,cold]
    ring
  obtain ⟨hlaw,hpos,hlap⟩ := conduct_balance (q := q)
    (by rw [hθ]; exact h.top) (by rw [hθ]; exact h.bottom)
  have hd : dist2 (vel q) 1 2 = (2*w)^2 := by
    rw [← norm_sq tangent_unit (2*w)]
    apply Finset.sum_congr rfl
    intro a _
    change (tangent a*w - tangent a*(-w))^2 = _
    ring
  have hd' : dist2 (vel q) 2 1 = (2*w)^2 := by
    rw [← hd]
    apply Finset.sum_congr rfl
    intro a _
    exact sub_sq_comm _ _
  have hc : coupling A q = gain z w := by
    have hs := h.slip
    rw [coupling,hgap,mul_div_cancel_left₀ _ (mul_pos (by norm_num) h.scale).ne',
      relative,hd,Real.sqrt_sq (by positivity),mul_div_cancel_left₀ _ (by norm_num)]
  refine ⟨⟨?_,?_⟩,hlaw,hpos,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    have hg : 0 ≤ gain z w / 2 :=
      div_nonneg (zero_le_one.trans (gain_ge z w)) (by norm_num)
    fin_cases i <;> fin_cases j <;> norm_num [resistance,hc,Matrix.cons_val,hg]
  · rw [hlap,hgap,show 2*A*z/2 = A*z by ring]
  · have hv : vel q =
        ![(air s V t x).v,fun a => tangent a*w,fun a => tangent a*(-w)] := by
      funext i
      fin_cases i <;> rfl
    funext i a
    fin_cases i <;> norm_num [force,lap,Fin.sum_univ_three,resistance,hc,hv,Matrix.cons_val] <;> ring
  · funext i
    fin_cases i <;>
      norm_num [PhaseDrag.heat,Fin.sum_univ_three,resistance,hc,hd,hd',Matrix.cons_val,
        show (⟨2,by decide⟩ : D) = 2 from rfl] <;> ring

end Kasumi.Bridge
#print axioms Kasumi.Bridge.theta_eq
#print axioms Kasumi.Bridge.conduct_edge
#print axioms Kasumi.Bridge.conduct_balance
#print axioms Kasumi.Bridge.exchange
