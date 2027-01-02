import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum

/-! Scalar postprocessing independent of any particular existence theorem.
The reference state is quantified only in the soundness argument. -/
noncomputable section
namespace Kasumi.HeatOrder
open Set

/-- A component with unchanged rate pays only its own residual.
The initial values agree and the state estimate holds up to the query. -/
theorem rate_bound {E : Type} [PseudoMetricSpace E] {X Y : ℝ → E} {A D d : ℝ → ℝ}
    {f : E → ℝ} {B L ε t : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ L)
    (ha : ContinuousOn A (Icc 0 t)) (hd : ContinuousOn D (Icc 0 t)) (hi : A 0 = D 0)
    (he : ∀ s ∈ Icc 0 t, dist (X s) (Y s) ≤ B)
    (hb : |A t - D t| ≤ B)
    (hx : ∀ s ∈ Ico 0 t, HasDerivWithinAt A (f (X s)) (Ici s) s)
    (hy : ∀ s ∈ Ico 0 t, HasDerivWithinAt D (d s) (Ici s) s)
    (hr : ∀ s ∈ Ico 0 t, |f (Y s) - d s| ≤ ε)
    (hf : ∀ s ∈ Ico 0 t, |f (X s) - f (Y s)| ≤ L * dist (X s) (Y s)) :
    |A t - D t| ≤ min B ((L*B + ε)*t) := by
  refine le_min hb ?_
  have h : ∀ s ∈ Ico 0 t, ‖f (X s) - d s‖ ≤ L*B + ε := by
    intro s hs
    rw [Real.norm_eq_abs]
    exact (abs_sub_le _ (f (Y s)) _).trans
      (add_le_add ((hf s hs).trans (mul_le_mul_of_nonneg_left
        (he s (Ico_subset_Icc_self hs)) hl)) (hr s hs))
  have h' := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f' := fun s => f (X s) - d s) (ha.sub hd)
    (fun s hs => (hx s hs).sub (hy s hs)) h t (right_mem_Icc.mpr ht)
  simpa only [Pi.sub_apply,hi,sub_self,sub_zero,Real.norm_eq_abs] using h'

theorem strict_order {x y a b u v : ℝ} (hx : |x-a| ≤ u) (hy : |y-b| ≤ v)
    (hg : u+v < b-a) : x < y := by
  have h₁ := (abs_le.mp hx).2
  have h₂ := (abs_le.mp hy).1
  linarith

def reading (i : Fin 5) : ℝ :=
  match i.val with
  | 0 => 9605919513722
  | 1 => 8608402400789
  | 2 => 2133437311132
  | 3 => 2133127788271
  | _ => 16427308657256

def rate (i : Fin 5) : ℝ :=
  match i.val with
  | 0 => 1277686843649
  | 1 => 1176738087088
  | 2 => 550300871954
  | 3 => 550300871954
  | _ => 2609853092582

def budget (i : Fin 5) :=
  min (927808 / 10^12 : ℝ) (((rate i / 10^12)*(927808 / 10^12) + 44044 / 10^12) * (1/8))

/-- The rational implication after the rates and numerical inputs have
been enclosed. Order of indices: drag, fluid, solid, slip, inlet shock. -/
theorem standard_order (z : Fin 5 → ℝ)
    (h : ∀ i, |z i - reading i / 2^48| ≤ budget i) :
    z 3 < z 2 ∧ z 2 < z 1 ∧ z 1 < z 0 ∧ z 0 < z 4 := by
  refine ⟨strict_order (h 3) (h 2) ?_,strict_order (h 2) (h 1) ?_,
    strict_order (h 1) (h 0) ?_,strict_order (h 0) (h 4) ?_⟩ <;>
    norm_num [budget,rate,reading,min_def]

theorem common_overlap :
    reading 2 / 2^48 - 927808 / 10^12 < reading 3 / 2^48 + 927808 / 10^12 := by
  norm_num [reading]

end Kasumi.HeatOrder
end
#print axioms Kasumi.HeatOrder.rate_bound
#print axioms Kasumi.HeatOrder.strict_order
#print axioms Kasumi.HeatOrder.standard_order
#print axioms Kasumi.HeatOrder.common_overlap
