import GrainExchangeBox

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! No packet is a tie. The direction formed with the ideal best
diagonal multiplier sends work only through the hot cell. The actual
integer update applies its entire impulse to the cold cell. -/

def idealLine (L : ℝ) :=
  distributed lineCase.map (trial lineCase (pulse L) 0 (factor lineCase) 1)

theorem strict_nearest {x : ℝ} {n : ℤ} (h : |(n:ℝ) - x| < 1/2) (j : ℤ) :
    Nearest x j ↔ j = n := by
  have ha (k : ℤ) (hk : k ≠ n) : |(n : ℝ) - x| < |(k : ℝ) - x| := by
    have hx := abs_lt.mp h
    rcases lt_or_gt_of_ne hk with hl|hr
    · have ht : (k : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt hl
      linarith only [ht,hx.1,hx.2,le_abs_self ((n:ℝ)-x),
        neg_le_abs ((k:ℝ)-x),h]
    · have ht : (n : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt hr
      linarith only [ht,hx.1,hx.2,le_abs_self ((k:ℝ)-x),h]
  constructor
  · intro hh
    exact by_contra fun hn => (not_le.mpr (ha j hn)) (hh n)
  · rintro rfl k
    by_cases h' : k=j
    · subst k
      exact le_rfl
    · exact (ha k h').le

theorem line_ticks {L : ℝ} (hL : 0 < L) (i : Three) (q : Point Unit) (k : Axis) :
    |(ticks i q k : ℝ) - L * idealLine L i q k| < 1/2 := by
  have hi : L * idealLine L i q k = (3*hot q) * lineWeight i q * unit 0 k := by
    rw [idealLine,distributed,line_trial]
    change L * (lineWeight i q * (3*hot q/L * unit 0 k)) = _
    field_simp
    ring
  rw [hi]
  by_cases hk : k = 0
  · subst k
    rcases hot_values q with h|h|h <;> fin_cases i <;>
      simp +decide [ticks,lineWeight,unit,h] <;> norm_num [abs_lt]
  · norm_num [ticks,hk,unit]

theorem line_nearest {L : ℝ} (hL : 0 < L) (i : Three) (q : Point Unit) (k : Axis) (j : ℤ) :
    Nearest (L * idealLine L i q k) j ↔ j = ticks i q k :=
  strict_nearest (line_ticks hL i q k) j

theorem line_rounding {L : ℝ} (hL : 0 < L) :
    Rounding L (fun _ _ => true) 0 (idealLine L) (idealLine L) ticks := by
  intro i q
  simp only [if_true,sub_self]
  exact ⟨fun k => by simp,fun k => (line_nearest hL _ _ _ _).mpr rfl⟩

theorem ticks_exact_load (i : Three) (q : Point Unit) :
    up 4194304 (weights lineCase.map (nodeMass lineCase.body) i q) =
      weights lineCase.map (nodeMass lineCase.body) i q := by
  rw [bead_weight]
  rcases hot_values q with h|h|h <;> fin_cases i <;>
    simp +decide [lineWeight,up,h] <;> norm_num

theorem ticks_diagonal :
    charged lineCase (upLoad lineCase 4194304) = factor lineCase := by
  funext q
  simp only [charged,upLoad,ticks_exact_load]
  rfl

theorem line_columns (L : ℝ) :
    columnSum (decode L ticks) = together lineCase ((8/L : ℝ) • unit 0) := by
  funext q k
  rw [integer_columns,together,bead_mass,smul_smul]
  by_cases h : k=0 <;> simp +decide [ticks,unit,Fin.sum_univ_succ,h]
  ring

theorem line_rows (L : ℝ) (i : Three) :
    rowSum (decode L ticks) i = if i=2 then (6/L : ℝ) • unit 0 else 0 := by
  funext k
  rw [integer_rows]
  by_cases h : k=0 <;> by_cases hi : i=2 <;> simp [ticks,h,hi,unit]

theorem line_work (L : ℝ) :
    impulseWork lineCase (pulse L) 0 (columnSum (decode L ticks)) (rowSum (decode L ticks)) = 0 := by
  have hz : ∀ q, siteVelocity lineCase.body 0 q = 0 :=
    fun q => rigid_translation _ 0 _
  have h : ∀ i, dot (cellVelocity lineCase.grid (pulse L) i) (rowSum (decode L ticks) i) = 0 := by
    intro i
    rw [pulse_cells,line_rows]
    split <;> simp [dot]
  simp only [impulseWork,h,hz]
  simp [dot]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.strict_nearest
#print axioms Kasumi.GrainExchange.line_ticks
#print axioms Kasumi.GrainExchange.line_nearest
#print axioms Kasumi.GrainExchange.line_rounding
#print axioms Kasumi.GrainExchange.ticks_exact_load
#print axioms Kasumi.GrainExchange.ticks_diagonal
#print axioms Kasumi.GrainExchange.line_columns
#print axioms Kasumi.GrainExchange.line_rows
#print axioms Kasumi.GrainExchange.line_work
