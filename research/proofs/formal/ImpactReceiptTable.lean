import ImpactEnvelopePulse

/-! Integer checks for a common-denominator caloric table and a compressive jump.
The triangular scan checks both tangents of every pair of distinct row indices. -/
namespace Kasumi.Impact.Envelope.Receipt

structure Row where
  τ : ℤ
  s : ℤ
  U : ℤ
  P : ℤ
  T : ℤ

noncomputable def value (d u : ℤ) : ℝ := (u : ℝ) / d

noncomputable def reading (d : ℤ) (a : Row) : Reading :=
  ⟨value d a.τ, value d a.s, value d a.U, value d a.P, value d a.T⟩

noncomputable def table (d : ℤ) (rows : List Row) (i : Fin rows.length) : Reading :=
  reading d (rows.get i)

def plane (d : ℤ) (a : Row) (τ s : ℤ) : ℤ :=
  a.U * d - a.P * (τ - a.τ) + a.T * (s - a.s)

def positiveRow (a : Row) : Bool := decide (0 < a.τ ∧ 0 < a.P ∧ 0 < a.T)

def intercept (d : ℤ) (a : Row) : ℤ := a.U*d + a.P*a.τ - a.T*a.s

/-- Split each signed input into positive and negative parts. Cross-row
products and sums then use only natural numbers in the kernel. -/
def below (d : ℤ) (a b : Row) : Bool :=
  Nat.blt ((intercept d a).toNat + (-(b.U*d)).toNat + a.T.toNat*b.s.toNat)
    ((-(intercept d a)).toNat + (b.U*d).toNat + a.T.toNat*(-b.s).toNat + a.P.toNat*b.τ.toNat)

def checkPairs (d : ℤ) : List Row → Bool
  | [] => true
  | a :: tail => tail.all (fun b => below d a b && below d b a) && checkPairs d tail

def checkTable (d : ℤ) (rows : List Row) : Bool :=
  decide (0 < d) && rows.all positiveRow && checkPairs d rows

def checkShock (d : ℤ) (rows : List Row) (l r : Fin rows.length) : Bool :=
  let a := rows.get l
  let b := rows.get r
  decide (0 < d ∧ b.τ < a.τ ∧ a.s < b.s ∧ a.P < b.P ∧
    2 * (b.U - a.U) * d = (a.P + b.P) * (a.τ - b.τ))

def checkKnown (rows : List Row) (l r i : Fin rows.length) : Bool :=
  decide ((rows.get r).τ = (rows.get i).τ ∧ (rows.get l).s = (rows.get i).s)

variable {d u v : ℤ} {rows : List Row} {l r i : Fin rows.length}

theorem value_pos (hd : 0 < d) (hu : 0 < u) : 0 < value d u :=
  div_pos (Int.cast_pos.mpr hu) (Int.cast_pos.mpr hd)

theorem value_nonneg (hd : 0 < d) (hu : 0 ≤ u) : 0 ≤ value d u :=
  div_nonneg (Int.cast_nonneg.mpr hu) (Int.cast_nonneg.mpr hd.le)

theorem value_lt (hd : 0 < d) (h : u < v) : value d u < value d v :=
  (div_lt_div_iff_of_pos_right (Int.cast_pos.mpr hd)).mpr (Int.cast_lt.mpr h)

theorem value_le (hd : 0 < d) (h : u ≤ v) : value d u ≤ value d v :=
  (div_le_div_iff_of_pos_right (Int.cast_pos.mpr hd)).mpr (Int.cast_le.mpr h)

theorem value_ne (hd : 0 < d) (h : u ≠ v) : value d u ≠ value d v :=
  fun e => h (Int.cast_injective (α := ℝ)
    ((div_left_inj' (Int.cast_pos.mpr hd).ne').mp e))

theorem value_scale (hd : 0 < d) (x : ℤ) : value d x = value (d*d) (x*d) := by
  have h : 0 < (d : ℝ) := Int.cast_pos.mpr hd
  simp only [value, Int.cast_mul]
  field_simp
  ring

theorem plane_value (hd : 0 < d) (a : Row) (τ s : ℤ) :
    supportPlane (reading d a) (value d τ) (value d s) = value (d*d) (plane d a τ s) := by
  have h : 0 < (d : ℝ) := Int.cast_pos.mpr hd
  simp only [supportPlane, reading, value, plane, Int.cast_add, Int.cast_sub, Int.cast_mul]
  field_simp
  ring

theorem strict_plane (hd : 0 < d) {a b : Row} (h : plane d a b.τ b.s < b.U*d) :
    supportPlane (reading d a) (reading d b).τ (reading d b).s < (reading d b).U := by
  change supportPlane _ (value d b.τ) (value d b.s) < value d b.U
  rw [plane_value hd, value_scale hd b.U]
  exact value_lt (mul_pos hd hd) h

theorem below_sound {a b : Row} (ha : positiveRow a = true) (hb : positiveRow b = true)
    (h : below d a b = true) : plane d a b.τ b.s < b.U*d := by
  have hP := (of_decide_eq_true ha).2.1
  have hT := (of_decide_eq_true ha).2.2
  have hτ := (of_decide_eq_true hb).1
  rw [below, Nat.blt_eq] at h
  have hz := Int.ofNat_lt.mpr h
  push_cast at hz
  rw [Int.toNat_of_nonneg hP.le, Int.toNat_of_nonneg hT.le,
    Int.toNat_of_nonneg hτ.le] at hz
  have e := Int.toNat_sub_toNat_neg (intercept d a)
  have e' := congrArg (a.T * ·) (Int.toNat_sub_toNat_neg b.s)
  unfold intercept at e hz
  unfold plane
  linear_combination hz - e - e' + Int.toNat_sub_toNat_neg (b.U*d)

theorem all_pairs (h : checkPairs d rows = true) :
    rows.Pairwise (fun a b => below d a b = true ∧ below d b a = true) := by
  induction rows with
  | nil => exact List.Pairwise.nil
  | cons a tail ih =>
    rw [checkPairs, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.mpr ⟨fun b hb => (Bool.and_eq_true _ _).mp (h.1 b hb), ih h.2⟩

theorem valid (h : checkTable d rows = true) : Valid (table d rows) := by
  rw [checkTable, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  have hd := of_decide_eq_true h.1.1
  have hpos := fun j : Fin rows.length => h.1.2 _ (rows.get_mem j)
  constructor
  · intro j
    have hj := of_decide_eq_true (hpos j)
    exact ⟨value_pos hd hj.1, value_pos hd hj.2.1, value_pos hd hj.2.2⟩
  · intro j k hjk
    have hp := List.pairwise_iff_get.mp (all_pairs h.2)
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact strict_plane hd (below_sound (hpos j) (hpos k) (hp j k hlt).1)
    · exact strict_plane hd (below_sound (hpos j) (hpos k) (hp k j hgt).2)

theorem compressive (h : checkShock d rows l r = true) : Compressive (table d rows) l r := by
  unfold checkShock at h
  obtain ⟨hd,hτ,hs,hP,hU⟩ := of_decide_eq_true h
  refine ⟨value_lt hd hτ, value_lt hd hs, value_lt hd hP, ?_⟩
  have hD : 0 < (d : ℝ) := Int.cast_pos.mpr hd
  have e := congrArg (Int.cast : ℤ → ℝ) hU
  push_cast at e
  simp only [table, reading, value]
  field_simp
  linear_combination (d : ℝ) * e

theorem known (h : checkKnown rows l r i = true) :
    target (table d rows) l r = site (table d rows i) := by
  unfold checkKnown at h
  obtain ⟨hτ,hs⟩ := of_decide_eq_true h
  simp only [target, site, table, reading, hτ, hs]

end Kasumi.Impact.Envelope.Receipt
#print axioms Kasumi.Impact.Envelope.Receipt.value_pos
#print axioms Kasumi.Impact.Envelope.Receipt.value_nonneg
#print axioms Kasumi.Impact.Envelope.Receipt.value_lt
#print axioms Kasumi.Impact.Envelope.Receipt.value_le
#print axioms Kasumi.Impact.Envelope.Receipt.value_ne
#print axioms Kasumi.Impact.Envelope.Receipt.value_scale
#print axioms Kasumi.Impact.Envelope.Receipt.plane_value
#print axioms Kasumi.Impact.Envelope.Receipt.strict_plane
#print axioms Kasumi.Impact.Envelope.Receipt.below_sound
#print axioms Kasumi.Impact.Envelope.Receipt.all_pairs
#print axioms Kasumi.Impact.Envelope.Receipt.valid
#print axioms Kasumi.Impact.Envelope.Receipt.compressive
#print axioms Kasumi.Impact.Envelope.Receipt.known
