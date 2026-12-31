import ImpactReceiptSquare

/-! Direct optimal rounding of the estimate and the guaranteed error to the
same grid. Only the outer integers of the two endpoints are needed. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Receipt
open Set

def GridRisk (X : ℝ → Prop) (e i j : ℤ) :=
  ∀ y, X y → |y-value e i| ≤ value e j

def minimumRadius (g h : Grid) := (h.right-g.left+1)/2
def firstEstimate (g h : Grid) := (g.left+h.right)/2
def lastEstimate (g h : Grid) := (g.left+h.right+1)/2

structure GridOptimum (X : ℝ → Prop) (e : ℤ) (g h : Grid) : Prop where
  all : ∀ i j, GridRisk X e i j ↔ h.right-j ≤ i ∧ i ≤ g.left+j
  threshold : ∀ j, (∃ i, GridRisk X e i j) ↔ minimumRadius g h ≤ j
  choices : ∀ i, GridRisk X e i (minimumRadius g h) ↔ firstEstimate g h ≤ i ∧ i ≤ lastEstimate g h

variable {X : ℝ → Prop} {e : ℤ} {g h : Grid} {a b : ℝ}

theorem on_grid (hw : a ≤ b) (ha : Bracket a e g) (hb : Bracket b e h)
    (hv : ∀ x, X x ↔ x ∈ spread a b) (i j : ℤ) :
    GridRisk X e i j ↔ h.right-j ≤ i ∧ i ≤ g.left+j := by
  have hc := spread_closure hw
  have h1 : GridRisk X e i j ↔ value e (i-j) ≤ a ∧ b ≤ value e (i+j) := by
    have he (x : ℝ) : |x-value e i| ≤ value e j ↔ x ∈ Icc (value e (i-j)) (value e (i+j)) := by
      rw [abs_le,mem_Icc,←value_sub,show value e (i+j) = value e i+value e j by
        rw [value,value,value,Int.cast_add,add_div]]
      constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
    constructor
    · intro hy
      have hh : spread a b ⊆ Icc (value e (i-j)) (value e (i+j)) :=
        fun x hx => (he x).mp (hy x ((hv x).mpr hx))
      have hs := closure_minimal hh isClosed_Icc
      rw [hc] at hs
      exact ⟨(hs (left_mem_Icc.mpr hw)).1,(hs (right_mem_Icc.mpr hw)).2⟩
    rintro ⟨hl,hr⟩ y hy
    exact (he y).mpr (Icc_subset_Icc hl hr (hc.subset (subset_closure ((hv y).mp hy))))
  rw [h1,bracket_left ha,bracket_right hb]
  omega

theorem grid_optimum (hw : a ≤ b) (ha : Bracket a e g) (hb : Bracket b e h)
    (hv : ∀ x, X x ↔ x ∈ spread a b) : GridOptimum X e g h := by
  have he := on_grid hw ha hb hv
  refine ⟨he,fun j => ?_,fun i => ?_⟩
  · simp only [he,minimumRadius]
    constructor
    · rintro ⟨i,h1,h2⟩
      omega
    exact fun h' => ⟨h.right-j,by omega⟩
  rw [he,firstEstimate,lastEstimate,minimumRadius]
  omega

variable {ι : Type*} {A : ι → Reading} {l r : ι}
  {E : (Plane → ℝ) → Prop} {o : Outputs}

theorem round_heat (hr : Report A l r E a b e g h) :
    GridOptimum (fun v => ∃ F, E F ∧ Reads A F ∧ dissipation A l r F = v) e g h :=
  grid_optimum (sub_le_sub_left hr.solution.ordered _) hr.low hr.high (heat_values hr.solution)

theorem round_rate (hr : Report A l r E a b e g h) (ho : Located A l r a b e o) :
    GridOptimum (fun v => ∃ F, E F ∧ Reads A F ∧ flux A l r*dissipation A l r F = v)
      e o.rateLow o.rateHigh :=
  grid_optimum (mul_le_mul_of_nonneg_left (sub_le_sub_left hr.solution.ordered _)
    (Real.sqrt_nonneg _)) ho.rateLow ho.rateHigh (heat_rate_values hr.solution hr.shock)

end Kasumi.Impact.Envelope.Receipt
#print axioms Kasumi.Impact.Envelope.Receipt.on_grid
#print axioms Kasumi.Impact.Envelope.Receipt.grid_optimum
#print axioms Kasumi.Impact.Envelope.Receipt.round_heat
#print axioms Kasumi.Impact.Envelope.Receipt.round_rate
