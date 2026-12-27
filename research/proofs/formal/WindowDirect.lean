import WindowSynthesis
import RawRankOptimal

/-! For the nested family only, use the two known product extrema. The
returned rational estimator attains the unrestricted minimax loss. Its
price stays fixed while the realizable price follows the width. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Condition.RealCenter BuriedFV
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {w η : ℚ}

def tripleGrid : List ℚ := [tripleData.t]
def tripleRange : Span := (486,490)
def freePrice : ℚ := 2/2205
def physicalPrice (w : ℚ) := factor w*freePrice

def nestedReport (η : ℚ) :=
  emit (plain tripleData) tripleRange tripleGrid (min η (2*freePrice))

theorem nested_endpoint (hw : w∈Set.Icc (1:ℚ) 2) (hp : 0<η) :
    Endpoint (plain tripleData) (observation (notch w)) tripleRange tripleGrid η pairRange := by
  have hi : validInput (course (plain tripleData) tripleGrid)=true := by
    norm_num [validInput,course,plain,tripleData,tripleGrid,qWindow]
  have he : Extremes (plain tripleData) (observation (notch w))
      tripleRange.1 tripleRange.2 := by
    simpa only [tripleRange,Rat.cast_ofNat] using gauge_ends (notch_range hw.1)
  exact ⟨plain_basis triple_basis,he,hp,by simp [qSteps,course,tripleGrid,plain],
    report_verified hi hp⟩

theorem direct_radius (hp : 0<η) : (nestedReport η).heatRadius=freePrice := by
  have hn := nested_endpoint (by norm_num : (1:ℚ)∈Set.Icc 1 2)
    (lt_min hp (by norm_num [freePrice] : 0<2*freePrice))
  apply Rat.cast_injective (α:=ℝ)
  rw [nestedReport,returned_radius hn,risk]
  rw [show (plain tripleData).t=tripleData.t by rfl,triple_value,triple_value]
  norm_num [freePrice,tripleRange]

theorem direct_report (hw : w∈Set.Icc (1:ℚ) 2) (hp : 0<η) :
    let δ := min η (2*freePrice)
    0<δ ∧ δ≤η ∧ (nestedReport η).finding.yes=true ∧
    Guarantee D g y₀ α L hL (plain tripleData) tripleGrid δ (nestedReport η)
       (FromRaw (a:=pairRange) D g y₀ α tripleData (nested w)) ∧
      (nestedReport η).joint=freePrice := by
  have hd := lt_min hp (by norm_num [freePrice] : 0<2*freePrice)
  have hn := nested_endpoint hw hd
  have hg := guaranteed D g y₀ α L hL hn
  rw [gauge_equiv,←gauge_same D g y₀ α hw] at hg
  refine ⟨hd,min_le_left _ _,rfl,hg,?_⟩
  have hq : min η (2*freePrice)≤2*(nestedReport η).heatRadius := by
    rw [direct_radius hp]
    exact min_le_right _ _
  exact (sharp_report hn hq).trans (direct_radius hp)

def comparePrice (x R : ℚ) : Ordering :=
  if x<R then .lt else if x=R then .eq else .gt

theorem price_comparison (x R : ℚ) : Says x R (comparePrice x R) := by
  rw [comparePrice]
  split
  · rw [Says]
    exact_mod_cast (show x<R from ‹_›)
  split
  · rw [Says]
    exact_mod_cast (show x=R from ‹_›)
  rw [Says]
  exact_mod_cast (show R<x from lt_of_le_of_ne (not_lt.mp ‹_›) (Ne.symm ‹_›))

theorem direct_decision (hw : w∈Set.Icc (1:ℚ) 2) (R : ℚ) :
    Classification (Attain D g y₀ α L hL (FromRaw (a:=pairRange) D g y₀ α tripleData (nested w))
       [tripleData.t]) R (comparePrice freePrice R) ∧
    Classification (Physical D g y₀ α L hL (FromRaw (a:=pairRange) D g y₀ α tripleData (nested w))
       [tripleData.t]) R (comparePrice (physicalPrice w) R) := by
  have hp := factor_price D g y₀ α L hL hw
  refine ⟨order_facts (fun K => ?_) (price_comparison freePrice R),
    order_facts (fun K => ?_) (price_comparison (physicalPrice w) R)⟩
  · simpa only [freePrice,Rat.cast_div,Rat.cast_ofNat] using (hp K).1
  simpa only [physicalPrice,freePrice,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using (hp K).2

end Kasumi.Window
#print axioms Kasumi.Window.nested_endpoint
#print axioms Kasumi.Window.direct_radius
#print axioms Kasumi.Window.direct_report
#print axioms Kasumi.Window.price_comparison
#print axioms Kasumi.Window.direct_decision
