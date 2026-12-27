import GrainExchangeQuantize
import GrainExchangeEnvelope

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Fixed-point impulses, with a sparse schedule and an explicit bound for
the pre-round error. All integer equalities here concern mathematical
integers. A machine implementation must reject overflowing accumulations. -/

abbrev Packets (C Q : Type*) := C → Q → Axis → ℤ

variable {Q : Type*} [Fintype Q]

def decode (L : ℝ) (t : Packets C Q) (i : C) (q : Q) : V :=
  fun k => (t i q k : ℝ) / L

omit [Fintype C] in
theorem integer_rows (L : ℝ) (t : Packets C Q) (i : C) (k : Axis) :
    rowSum (decode L t) i k = (↑(∑ q, t i q k) : ℝ) / L := by
  simp [rowSum,decode,sum_apply,sum_div]

omit [Fintype Q] in
theorem integer_columns (L : ℝ) (t : Packets C Q) (q : Q) (k : Axis) :
    columnSum (decode L t) q k = (↑(∑ i, t i q k) : ℝ) / L := by
  simp [columnSum,decode,sum_apply,sum_div]

theorem integer_balance (t : Packets C Q) (k : Axis) :
    (∑ i, ∑ q, t i q k) = ∑ q, ∑ i, t i q k := sum_comm

def radius (L : ℝ) (W : C → Q → Bool) (eps : C → Q → V)
    (i : C) (q : Q) : V :=
  fun k => if W i q then 1/(2*L) + eps i q k else 0

def Rounding (L : ℝ) (W : C → Q → Bool) (eps Y A : C → Q → V)
    (t : Packets C Q) :=
  ∀ i q, if W i q then
    Boxed (Y i q - A i q) (eps i q) ∧
    (∀ k, Nearest (L * Y i q k) (t i q k))
  else A i q = 0 ∧ ∀ k, t i q k = 0

omit [Fintype C] [Fintype Q] in
theorem fixed_error {L : ℝ} (hL : 0 < L) {W : C → Q → Bool} {eps Y A : C → Q → V}
    {t : Packets C Q} (h : Rounding L W eps Y A t) :
    ∀ i q, Boxed (decode L t i q - A i q) (radius L W eps i q) := by
  intro i q k
  have hi := h i q
  cases hw : W i q
  · simp only [hw,Bool.false_eq_true,if_false] at hi
    simp [decode,radius,hw,hi.1,hi.2]
  · simp only [hw,if_true] at hi
    simp only [Pi.sub_apply,radius,hw,if_true,decode]
    exact nearest_error hL _ (hi.2 k) (hi.1 k)

theorem quantified_lower (hc : Closed a.grid u)
    (d : Point B → ℝ) (hd : ∀ q, factor a q ≤ d q) (θ : ℝ)
    {L : ℝ} (hL : 0 < L) {W : C → Point B → Bool}
    {eps Y : C → Point B → V} {t : Packets C (Point B)}
    (h : Rounding L W eps Y (distributed a.map (trial a u z d θ)) t) :
    let J := trial a u z d θ
    floorPay a u z d θ + allowance a d J - errorRadius a u z J (radius L W eps)
      ≤ depositLoss a u z (decode L t) := by
  dsimp only
  have hpos (q) := (factor_pos a q).trans_le (hd q)
  rw [← trial_budget _ _ _ _ _ hpos]
  exact observed_lower _ _ _ _ _ hc _ (fixed_error hL h)

theorem certified_rounded (hc : Closed a.grid u)
    (d : Point B → ℝ) (hd : ∀ q, factor a q ≤ d q) (θ : ℝ)
    {L : ℝ} (hL : 0 < L) {W : C → Point B → Bool}
    {eps Y : C → Point B → V} {t : Packets C (Point B)}
    (h : Rounding L W eps Y (distributed a.map (trial a u z d θ)) t)
    (enough : errorRadius a u z (trial a u z d θ) (radius L W eps) ≤ floorPay a u z d θ) :
    0 ≤ depositLoss a u z (decode L t) ∧
      linearDrift a u z (columnSum (decode L t)) (rowSum (decode L t)) = 0 := by
  refine ⟨le_trans ?_ (quantified_lower a u z hc d hd θ hL h), deposit_conserved _ _ _ _⟩
  exact sub_nonneg.mpr (enough.trans (le_add_of_nonneg_right (allowance_nn _ _ hd _)))

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.integer_rows
#print axioms Kasumi.GrainExchange.integer_columns
#print axioms Kasumi.GrainExchange.integer_balance
#print axioms Kasumi.GrainExchange.fixed_error
#print axioms Kasumi.GrainExchange.quantified_lower
#print axioms Kasumi.GrainExchange.certified_rounded
