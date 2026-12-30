import ImpactBlockingThermometry
import ImpactBlockingRigidity

/-! Local rigidity in the two-point experiment. The heat derivative along any
smooth price path through the worst observation is fixed whenever it exists. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Two
open Quadratic Set Receipt

def worst : Quote := (5,1/2)

theorem unit_data : FitsTable 1 A := by
  simpa only [A,show value 1 1 = 1 by norm_num [value]] using (CappedCheck.sound audited).2

theorem unit_hidden : pair 1 0 ∉ range (site ∘ A) := by
  have h := CappedCheck.away (D := 1) (by decide) hidden
  change target A l r ∉ range (site ∘ A) at h
  rwa [target_eq] at h

theorem right_volume : (A r).τ = 1 := by
  norm_num [A,table,r,data,reading,value,List.get]

theorem left_entropy : (A l).s = 0 := by
  norm_num [A,table,l,data,reading,value,List.get]

theorem critical_peak :
    Stationary (width 1 1 0 0 0 A) (49/4) worst (multipliers full) ∧
    Minima 1 1 0 A worst l r := by
  obtain ⟨_,hm,hs⟩ := check_iff.mp full_check
  have h1 : scoreOf full = 49/4 := by norm_num [scoreOf,full,value]
  have h2 : quoteOf full = worst := by
    norm_num [quoteOf,full,worst,prices,value]
  have h3 : value 1 1 = 1 := by norm_num [value]
  have h4 : value 1 0 = 0 := by norm_num [value]
  unfold widths at hs
  change Stationary (width (value 1 1) (A r).τ (A l).s (value 1 0) (value 1 0) A)
    (scoreOf full) (quoteOf full) (multipliers full) at hs
  change Minima (value 1 1) (A r).τ (A l).s A (quoteOf full) l r at hm
  rw [h3,h4,right_volume,left_entropy,h1,h2] at hs
  rw [h3,right_volume,left_entropy,h2] at hm
  exact ⟨hs,hm⟩

theorem high_unique : ∀ k, r ≠ k → high 1 1 0 A worst r < high 1 1 0 A worst k := by
  intro k
  change Fin 2 at k
  fin_cases k <;> norm_num [r,high,eval,Quadratic.upper,A,table,data,reading,value,
    List.get,worst,normSq]

variable {g : Quote → ℝ} {a b c : ℝ}

theorem energy_equiv (hg : HeatRisk 1 0 0 A l r g (49/8)) :
    Risk 1 1 0 0 0 A (fun s => 64-g s) (49/4/2) := by
  intro F hF hr
  have he := (caloric _ _).mp hg F hF.1 hr
  rw [abs_le] at he ⊢
  constructor <;> linarith

theorem fixed_value (hg : HeatRisk 1 0 0 A l r g (49/8)) : g worst = 135/4 := by
  letI : Nonempty (Fin data.length) := ⟨l⟩
  have he := touches one_pos le_rfl le_rfl unit_data unit_hidden critical_peak.1
    (by norm_num) (by norm_num [worst]) (by norm_num [worst]) critical_peak.2 (energy_equiv hg)
  have hh : high 1 1 0 A worst r = 291/8 := by
    norm_num [r,high,eval,Quadratic.upper,A,table,data,reading,value,List.get,worst,normSq]
  rw [hh] at he
  linarith

theorem fixed_slope (hg : HeatRisk 1 0 0 A l r g (49/8))
    (hd : HasDerivAt (fun x => g (5+x*a,1/2+x*b)) c 0) :
    c = -2*a + (5/2)*b := by
  have h (z w : ℝ) : HasDerivAt (fun x => z+x*w) w 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const w).const_add z)
  letI : Nonempty (Fin data.length) := ⟨l⟩
  have he := necessary_slope one_pos le_rfl le_rfl unit_data unit_hidden critical_peak.1
    (by norm_num) (by norm_num [worst]) (by norm_num [worst]) critical_peak.2 high_unique
    (energy_equiv hg) (h 5 a) (h (1/2) b) (by simp [worst]) (hd.const_sub 64)
  norm_num [gx,gy,Quadratic.upper,A,r,table,data,reading,value,List.get,worst] at he
  linarith

end Kasumi.Impact.Envelope.Blocking.Two
#print axioms Kasumi.Impact.Envelope.Blocking.Two.unit_data
#print axioms Kasumi.Impact.Envelope.Blocking.Two.unit_hidden
#print axioms Kasumi.Impact.Envelope.Blocking.Two.right_volume
#print axioms Kasumi.Impact.Envelope.Blocking.Two.left_entropy
#print axioms Kasumi.Impact.Envelope.Blocking.Two.critical_peak
#print axioms Kasumi.Impact.Envelope.Blocking.Two.high_unique
#print axioms Kasumi.Impact.Envelope.Blocking.Two.energy_equiv
#print axioms Kasumi.Impact.Envelope.Blocking.Two.fixed_value
#print axioms Kasumi.Impact.Envelope.Blocking.Two.fixed_slope
