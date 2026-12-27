import HigherExtend

/-! At fixed last moment difference the least visible pair simultaneously maximizes the response of interest. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

theorem segment (h : Response a N D) (hn : 2≤N)
    (hv : Admits a v) (hw : Admits a w) (hvw : v≤w) :
    arc a N D v≤arc a N D w := by
  rcases a.valid.eq_or_lt with ha|ha
  · have he := hv.1.antisymm (hv.2.trans_eq ha.symm)
    have hf := hw.1.antisymm (hw.2.trans_eq ha.symm)
    rw [←he,←hf]
  by_cases he : w=a.lo
  · rw [le_antisymm hvw (he ▸ hv.1)]
  have h₁ : Smooth a (N+1) D :=
    ⟨fun i hi => h.smooth.cont i (by omega),fun i hi => h.smooth.der i (by omega)⟩
  have h₂ : (chart a w).lo<(chart a w).hi :=
    (lt_of_le_of_ne hw.1 (Ne.symm he)).trans_eq (end_eq hw).symm
  have h₃ : (chart a v).hi≤(chart a w).hi := by rw [end_eq hv,end_eq hw];exact hvw
  obtain ⟨z,hz,hh⟩ := two_widths (c:=chart a v) h₁ hn h₂ rfl (sub hw) rfl h₃
  rw [←sub_nonneg,arc,arc,hh]
  exact mul_nonneg (sub_nonneg.mpr (mass_le N hv hw hvw)) (h.sign _ hz)

theorem arc_nonneg (h : Response a N D) (hn : 2≤N) (hv : Admits a v) :
    0≤arc a N D v := (bare hn a D).symm.trans_le (segment h hn (left a) hv hv.1)

theorem comparison (h : Response a N D) (hn : 2≤N) (hp : Pair N S T)
    (hv : Admits a v) (he : |lastGap N S T|=mass a N v) (hg : inverse T ≤ inverse S) :
    ∃ z, Admits a z ∧
      arc a N D v-diff D S T =
      ((N:ℝ)+1)*|lastGap N S T| *(mean S-midpoint (chart a v))*D (N+1) z :=
  shape_part (b:=chart a v) (c:=chart a v) hn hp hg rfl (sub hv) rfl le_rfl he h.smooth

theorem measure_minimum (h : Probe a N D) (hn : 2≤N) (hp : Pair N S T)
    (hv : Admits a v) (he : |lastGap N S T|=mass a N v) (hg : inverse T ≤ inverse S) :
    arc a N D v≤diff D S T := by
  obtain ⟨z,hz,hz'⟩ := comparison h.toResponse hn hp hv he hg
  have hm := nonnegative_displacement (b:=chart a v) (c:=chart a v) hn hp hg rfl (sub hv) rfl le_rfl he
  rw [←sub_nonpos,hz']
  exact mul_nonpos_of_nonneg_of_nonpos (weight_nonneg (abs_nonneg _) hm _) (h.slope z hz)

theorem target_maximum (h : Target a N D) (hn : 2≤N) (hp : Pair N S T)
    (hv : Admits a v) (he : |lastGap N S T|=mass a N v) (hg : inverse T ≤ inverse S) :
    diff D S T≤arc a N D v := by
  obtain ⟨z,hz,hz'⟩ := comparison h.toResponse hn hp hv he hg
  have hm := nonnegative_displacement (b:=chart a v) (c:=chart a v) hn hp hg rfl (sub hv) rfl le_rfl he
  rw [←sub_nonneg,hz']
  exact mul_nonneg (weight_nonneg (abs_nonneg _) hm _) (h.slope z hz)

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.segment
#print axioms Kasumi.Buried.Moment.Higher.arc_nonneg
#print axioms Kasumi.Buried.Moment.Higher.comparison
#print axioms Kasumi.Buried.Moment.Higher.measure_minimum
#print axioms Kasumi.Buried.Moment.Higher.target_maximum
