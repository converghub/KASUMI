import CaseForceCubeProjection
import CaseForceCubePeak
import CaseForceCubeSigns

/-! The cube-x finite graph. The 116-cell demand and linear force
coefficients are inputs, after exact P2 integration in the encoder.
The certified operations here start with those integer tables and the
archived binary64 operands. Only the subtraction before lifting varies. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.PressureWork Kasumi.CaseForce.Binary64

theorem even_field (u : Vec Edge) : (∀ e, RoundEven (input e) (u e)) ↔ u = field 0 := by
  constructor
  · exact fun h => funext fun e => round_unique (to_even e) (h e)
  · rintro rfl
    exact to_even

theorem away_field (u : Vec Edge) : (∀ e, RoundAway (input e) (u e)) ↔ u = field awayCode := by
  constructor
  · exact fun h => funext fun e => away_unique (to_away e) (h e)
  · rintro rfl
    exact to_away

theorem policy_ratio :
    908 * |drag (field awayCode)| < |drag (field 0)| ∧
    |drag (field 0)| < 909 * |drag (field awayCode)| := by
  rw [abs_of_neg policy_signs.1,abs_of_pos policy_signs.2]
  obtain ⟨ha,hb,hc,hd⟩ := policy_bands
  constructor <;> apply lt_of_mul_lt_mul_left _ ticks_pos.le <;> linarith only [ha,hb,hc,hd]

/-- Among all nearest fields, the ties-away choice alone minimizes the
absolute drag error. Exactly two ties actually change under this rule. -/
theorem uniform_reversal (u v : Vec Edge)
    (he : ∀ e, RoundEven (input e) (u e)) (ha : ∀ e, RoundAway (input e) (v e)) :
    drag u < 0 ∧ 0 < drag v ∧ 908 * |drag v| < |drag u| ∧ |drag u| < 909 * |drag v| ∧
    (∀ e, v e ≠ u e ↔ e = 69 ∨ e = 85) ∧ peak u = peak v ∧
    ∀ z, Rounded z → (|drag z| ≤ |drag v| ↔ z = v) := by
  rw [(even_field u).mp he,(away_field v).mp ha]
  refine ⟨policy_signs.1,policy_signs.2,policy_ratio.1,policy_ratio.2,
    fun e => (face_census e).2.2.2.2.2,?_,unique_best⟩
  exact (faithful_peak _ (rounded_faithful (fields_nearest 0))).1.trans
    (faithful_peak _ (rounded_faithful (fields_nearest awayCode))).1.symm

theorem changed_iff (s : Code) (e : Edge) : field s e ≠ field 0 e ↔ useAlt s e = true := by
  cases h : slot e with
  | none => simp only [at_strict s h,useAlt,h,ne_eq,not_true_eq_false,Bool.false_eq_true]
  | some j =>
    rw [←point_of_slot h,at_bit,useAlt,at_point]
    have hn := (midpoint (point j) (by rw [at_point]; rfl)).1
    cases hb : bit s j <;> simp [hb,hn]

/-- Zero-based free edges. These correspond to archive faces 118 and 170,
then one additional change at archive face 156. -/
theorem pair_masks (e : Edge) :
    (field 20 e ≠ field 0 e ↔ e = 85 ∨ e = 125) ∧
    (field 28 e ≠ field 0 e ↔ e = 85 ∨ e = 114 ∨ e = 125) := by
  have h : every (fun i => decide ((useAlt 20 i = true ↔ i = 85 ∨ i = 125) ∧
      (useAlt 28 i = true ↔ i = 85 ∨ i = 114 ∨ i = 125))) = true := by decide +kernel
  rw [changed_iff,changed_iff]
  exact of_decide_eq_true ((every_eq _).mp h e)

theorem single_midpoint :
    Rounded (field 20) ∧ Rounded (field 28) ∧
    Tie (input 114) (field 20 114) (field 28 114) ∧
    field 28 114 = field 20 114 + 1 / 2^59 ∧
    (∀ e : Edge, e ≠ 114 → field 28 e = field 20 e) ∧
    peak (field 20) = peak (field 28) ∧
    drag (field 20) < 0 ∧ 0 < drag (field 28) ∧
    10 * |drag (field 20)| < |drag (field 28)| := by
  refine ⟨fields_nearest 20,fields_nearest 28,?_,pair_field.1,pair_field.2,?_,pair_drag⟩
  · have a : useAlt 20 114 = false := by decide +kernel
    have b : useAlt 28 114 = true := by decide +kernel
    have t := midpoint 114 (by decide +kernel)
    rw [even_eq] at t
    rw [field,field,pick,pick,Row.pick,Row.pick,a,b,if_neg Bool.false_ne_true,if_pos rfl]
    exact t
  · exact (faithful_peak _ (rounded_faithful (fields_nearest 20))).1.trans
      (faithful_peak _ (rounded_faithful (fields_nearest 28))).1.symm

/-- The three leaders stay fixed even for non-nearest faithful choices.
Counts are cardinalities of real-valued fields, not counts of encoder rows. -/
theorem cube_reversal :
    Nat.card {u : Vec Edge // FaithfulField u} = 2048 ∧
    Nat.card {u : Vec Edge // Rounded u} = 128 ∧
    Nat.card {u : Vec Edge // Rounded u ∧ 0 < drag u} = 44 ∧
    Nat.card {u : Vec Edge // Rounded u ∧ drag u < 0} = 84 ∧
    (∀ u, FaithfulField u → peak u = decode firstZ ∧
      residual u 77 = decode firstZ ∧ residual u 24 = decode secondZ ∧
      residual u 75 = decode thirdZ ∧
      ∀ i, i ≠ 77 → i ≠ 24 → i ≠ 75 → |residual u i| < decode thirdZ) ∧
    (∀ e, RoundEven (input e) (field 0 e) ∧ RoundAway (input e) (field awayCode e)) ∧
    drag (field 0) < 0 ∧ 0 < drag (field awayCode) :=
  ⟨count_faithful,count_nearest,sign_counts.1,sign_counts.2,
    fun u h => ⟨(faithful_peak u h).1,leading_three (width_bound h)⟩,
    fun e => ⟨to_even e,to_away e⟩,policy_signs⟩

end Kasumi.CaseForce.Cube

#print axioms Kasumi.CaseForce.Cube.even_field
#print axioms Kasumi.CaseForce.Cube.away_field
#print axioms Kasumi.CaseForce.Cube.policy_ratio
#print axioms Kasumi.CaseForce.Cube.uniform_reversal
#print axioms Kasumi.CaseForce.Cube.changed_iff
#print axioms Kasumi.CaseForce.Cube.pair_masks
#print axioms Kasumi.CaseForce.Cube.single_midpoint
#print axioms Kasumi.CaseForce.Cube.cube_reversal
