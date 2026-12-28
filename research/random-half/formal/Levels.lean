import Variance
import SmoothBase

/-! A hard-budget multilevel estimator. Every scale is unbiased for the
same total before a final shrink. Observations may overlap arbitrarily
between the supported stencils. -/
noncomputable section
namespace Kasumi
open Finset OrderLaw.Oracle Smooth

variable {V E I : Type} [DecidableEq V] [Fintype E] [Fintype I] [Nonempty I]
  {G : Net V E} {A : Finset V}

/-- Number of independent replicates at a scale of cost c. -/
def copies (a c : ℕ) := a/c+1

theorem copy_cost (a : ℕ) {c : ℕ} (hc : 0 < c) :
    a ≤ copies a c * c ∧ copies a c * c ≤ a+c := by
  unfold copies
  rw [Nat.add_mul,one_mul]
  have h := Nat.mod_add_div a c
  rw [Nat.mul_comm c] at h
  have := Nat.mod_lt a hc
  omega

private theorem experiment {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (f : I → (V → ℝ) → ℝ) (ht : ∀ r, (∑ i, f i r) = total A r)
    (hr : ∀ i, Reads c (f i)) (hl : ∀ i, LinearRule (f i)) :
    Unbiased G (copies a c * c) (total A)
      (fun r => ((Fintype.card I : ℝ) / a) * (c * energy (fun i => f i r))) := by
  have hn : 0 < copies a c := Nat.succ_pos _
  have h := (Unbiased.draw (G := G) f hr hl ht).replicate hn
  refine h.relax le_rfl fun r _ => ?_
  let K := energy fun i => f i r
  change (Fintype.card I * K - (total A r)^2)/(copies a c:ℝ) ≤ _
  have hk : 0 ≤ K := sum_nonneg fun _ _ => sq_nonneg _
  have hcost : (a:ℝ) ≤ copies a c * (c:ℝ) := by exact_mod_cast (copy_cost a hc).1
  have hb := mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ (Fintype.card I:ℝ) * K by positivity)
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
  apply le_trans (sub_le_self _ (sq_nonneg _))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr ha)]
  change (Fintype.card I * K) * a ≤ Fintype.card I * (c*K) * copies a c
  linarith only [hb]

theorem shrink_half {F B d m : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hf : |F| ≤ 2*m) (hb : 3*B ≤ 4*m^2*d^2) :
    (F - 3/(4*d)*(d*F))^2 + (3/(4*d))^2 * B ≤ m^2 := by
  have he := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hf
  rw [sq_abs] at he
  have he' := mul_le_mul_of_nonneg_right he (sq_nonneg d)
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith only [hb,he']

/-- cost j bounds the number of cells read by a stencil, not an
expected number. The energy sum is checked for each fixed r. -/
theorem levels_experiment {d a : ℕ} {R : ℝ} (ha : 0 < a)
    (c : ℕ → ℕ) (hc : ∀ j, 0 < c j) (f : ℕ → I → (V → ℝ) → ℝ)
    (hr : ∀ j i, Reads (c j) (f j i)) (hl : ∀ j i, LinearRule (f j i))
    (ht : ∀ j r, (∑ i, f j i r) = total A r)
    (he : ∀ r, Input G r → Fintype.card I *
      (∑ j ∈ range d, (c j : ℝ) * energy (fun i => f j i r)) ≤ R*a) :
    Unbiased G (d*a + ∑ j ∈ range d, c j) (fun r => d*total A r) (fun _ => R) := by
  let B := fun j r => ((Fintype.card I : ℝ)/a) * (c j * energy (fun i => f j i r))
  let C := fun j => copies a (c j) * c j
  have hc' : (∑ j ∈ range d, C j) ≤ d*a + ∑ j ∈ range d, c j := by
    apply (sum_le_sum (s := range d) (fun j _ => (copy_cost a (hc j)).2)).trans
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
  have hu := Unbiased.sum (G := G) (range d) C (fun _ => total A) B
    (fun j _ => experiment ha (hc j) (f j) (ht j) (hr j) (hl j))
  simp only [sum_const,card_range,nsmul_eq_mul] at hu
  refine hu.relax hc' ?_
  intro r h
  dsimp only [B]
  rw [← mul_sum,div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr ha)]
  exact he r h

theorem levels {d a : ℕ} {m : ℝ} (hd : 0 < d) (ha : 0 < a) (hm : 0 < m)
    (c : ℕ → ℕ) (hc : ∀ j, 0 < c j) (f : ℕ → I → (V → ℝ) → ℝ)
    (hr : ∀ j i, Reads (c j) (f j i)) (hl : ∀ j i, LinearRule (f j i))
    (ht : ∀ j r, (∑ i, f j i r) = total A r)
    (hF : ∀ r, Input G r → |total A r| ≤ 2*m)
    (he : ∀ r, Input G r → 3 * Fintype.card I *
      (∑ j ∈ range d, (c j : ℝ) * energy (fun i => f j i r)) ≤ 4*m^2*d^2*a) :
    LinearCan G A (d*a + ∑ j ∈ range d, c j) m := by
  have hu := levels_experiment (d:=d) (G:=G) (A:=A) (R:=4*m^2*d^2/3)
    ha c hc f hr hl ht (fun r h => by linarith only [he r h])
  apply (hu.scale (3/(4*d))).absolute hm
  intro r h
  exact shrink_half hm (Nat.cast_pos.mpr hd) (hF r h) (by linarith)

end Kasumi
#print axioms Kasumi.levels
