import InteriorRankRead

/-! A four-pressure certificate. Omitting the second rank loses general decisions at width 1/128. At 1/64 the same pair already prices even full reports. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

def sampleBands : Bands 4 :=
  ⟨![1/8,1/4,3/8,7/8], ![7/64,17/64,23/64,7/8], ![1/8,9/32,3/8,57/64],1/6144⟩

theorem trial_valid : accepted sampleBands=true := by decide +kernel

theorem trial_marks : mark sampleBands (1/128) 1=.gt ∧
    (∀ i : Fin 4, i≠1 → mark sampleBands (1/128) i=.lt) ∧
    (∀ i : Fin 4, mark sampleBands (1/64) i=.lt) := by decide +kernel

theorem trial_loses : ¬Retains {i : Fin 4 | i≠1} ((1/128:ℚ):ℝ) :=
  missing_test (by decide) trial_valid trial_marks.1 (fun i h => trial_marks.2.1 i h)

theorem trial_price : price sampleBands 2 10 (1/128)=29/1354528 := by decide +kernel

open Buried.Moment.Higher Buried.Moment.Higher.Optic BuriedFV
def testBand : Buried.Range := ⟨2,10,by norm_num,by norm_num⟩

theorem trial_schedule : Schedule testBand [1/128] := by
  constructor
  · intro x hx
    rw [List.mem_singleton] at hx
    rw [hx]
    norm_num
  norm_num [window,testBand,speed]

theorem trial_raw (D : ℝ) (b₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
    (h : Lobe.solves D b₀ y₀ α L hL testBand 3 [1/128] ((1/64:ℚ):ℝ) r) : 29/1354528≤r := by
  have hτ : ([1/128]: List ℝ).sum=((1/128:ℚ):ℝ) := by norm_num
  have h₀ := raw_price D b₀ y₀ α L hL (l:=2) (u:=10) (by norm_num [testBand]) (by decide)
    trial_schedule (by norm_num [testBand]) (by norm_num [testBand]) hτ trial_valid (by norm_num)
    (fun i _ => trial_marks.2.2 i) h
  rw [trial_price] at h₀
  simpa using h₀

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.trial_valid
#print axioms Kasumi.InteriorRank.trial_marks
#print axioms Kasumi.InteriorRank.trial_loses
#print axioms Kasumi.InteriorRank.trial_price
#print axioms Kasumi.InteriorRank.trial_schedule
#print axioms Kasumi.InteriorRank.trial_raw
