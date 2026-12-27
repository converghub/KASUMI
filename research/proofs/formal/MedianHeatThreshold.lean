import MedianHeatContinuity
import MedianHeatPrecision

/-! A sharp inverse design rule. Below saturation a unique width meets the target exactly. Otherwise all nonnegative widths are feasible. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
variable {A : Range}

def atBudget (A : Range) (t B d : ℝ) :=
  d∈Ico (0:ℝ) (1/4) ∧ risk A.lo A.hi t d=B

theorem maximum (ha : A.lo<A.hi) (ht : 0≤t) (hd : 0≤d) :
    risk A.lo A.hi t d≤risk A.lo A.hi t (1/4) := by
  rcases le_total d (1/4) with h|h
  · exact risk_order ha ht hd h
  rw [risk_saturated ha h,risk_saturated ha (le_refl (1/4:ℝ))]

theorem width_exists (ha : A.lo<A.hi) (ht : 0<t) (hb : 0≤B)
    (hu : B<risk A.lo A.hi t (1/4)) : ∃! d, atBudget A t B d := by
  have hx : B∈Icc (risk A.lo A.hi t 0) (risk A.lo A.hi t (1/4)) :=
    ⟨by rwa [risk_zero],hu.le⟩
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc (by norm_num) (risk_continuous ha t) hx
  have h : d<1/4 := by
    exact lt_of_le_of_ne hd.2 (by rintro rfl;exact hu.ne he.symm)
  refine ⟨d,⟨⟨hd.1,h⟩,he⟩,fun r hr => ?_⟩
  rcases lt_trichotomy r d with h₁|h₁|h₁
  · exact False.elim ((risk_increases ha ht hr.1.1 h₁ hd.2).ne (hr.2.trans he.symm))
  · exact h₁
  exact False.elim ((risk_increases ha ht hd.1 h₁ hr.1.2.le).ne (he.trans hr.2.symm))

theorem threshold_iff (ha : A.lo<A.hi) (ht : 0<t) (hw : atBudget A t B w) (hd : 0≤d) :
    risk A.lo A.hi t d≤B ↔ d≤w := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hn
    have hm := lt_min hn hw.1.2
    have he := risk_increases ha ht hw.1.1 hm (min_le_right d (1/4))
    exact not_le.mpr he (((risk_order ha ht.le (hw.1.1.trans hm.le)
      (min_le_left d (1/4))).trans h).trans_eq hw.2.symm)
  exact fun h => (risk_order ha ht.le hd h).trans_eq hw.2

open Transfer.Compact.Packet
variable (I : Input 0) (hi : I.ok=true) (ht : 0<I.time)
variable {E : ℚ}
def admissible (I : Input 0) (hi : I.ok=true) (E x : ℚ) := pass I hi x E
def widthBox (I : Input 0) (hi : I.ok=true) (E : ℚ) (j : ℕ) :=
  Transfer.Compact.find (admissible I hi E) (1/4) j

include ht hi in
theorem width_box (hw : atBudget (domain I hi) I.time E w) (j : ℕ) :
    Transfer.Compact.Fits (1/4) w j (widthBox I hi E j) := by
  have hx : w∈Icc (0:ℝ) ((1/4:ℚ):ℝ) := ⟨hw.1.1,by simpa using hw.1.2.le⟩
  apply Transfer.Compact.fits hx
  intro z hz _
  exact (pass_spec I hi ht hz).trans
    (threshold_iff (open_domain I hi) (Rat.cast_pos.mpr ht) hw (Rat.cast_nonneg.mpr hz))

include ht hi in
theorem width_plan (he : 0≤E) (h : pass I hi (1/4) E=false) :
    ∃! w, atBudget (domain I hi) I.time E w := by
  have hn := (pass_spec I hi ht (by norm_num : (0:ℚ)≤1/4) (E:=E)).not.mp
    (by rw [h];decide)
  apply width_exists (open_domain I hi) (Rat.cast_pos.mpr ht) (Rat.cast_nonneg.mpr he)
  simp only [allowance,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hn
  exact not_le.mp hn

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.maximum
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.width_exists
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.threshold_iff
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.width_box
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.width_plan
