import RawRankOptimal

/-! Automatic branch selection. Interval endpoints are passed in nondecreasing order, ties allowed. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}
open BuriedFV
variable {B : List Span} {rs : List Cut} {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {J : Span} {S : List Band}

def orderedBands (B : List Span) : Bool :=
  decide ((B.map Prod.fst).Pairwise (·≤·) ∧ (B.map Prod.snd).Pairwise (·≤·))

def input (o : PressureScan.Data) (B : List Span) (grid : List ℚ) (η : ℚ) :=
  decide (orderedBands B=true ∧ o.n=B.length ∧ ready (plain o) grid η=true)

theorem band_order (B : List Span) : orderedBands B=true ↔ Chain B := by
  simp [orderedBands,Chain,lows,highs,List.pairwise_map]

theorem input_test (o : PressureScan.Data) (B : List Span) (grid : List ℚ) (η : ℚ) :
    input o B grid η=true ↔ Chain B ∧ o.n=B.length ∧ ready (plain o) grid η=true := by
  simp [input,band_order]

structure Answer where
  data : Summary
  direct : Bool
  ask : ℚ → Ordering

def viaCorners (o : PressureScan.Data) (B : List Span) (grid : List ℚ) (η : ℚ) :=
  let r := selected o B grid η
  Answer.mk r true (compareRiskQ r)

def solve (o : PressureScan.Data) (B : List Span) (grid : List ℚ) (η : ℚ) : Option (Option Answer) :=
  if input o B grid η then
    if validate (plain o) (rawSpan o B) then
      some (some (viaCorners o B grid η))
    else
      match hr : broadSolve (plain o) (evidence (plain o) (cuts B)) grid η with
      | none => none
      | some none => some none
      | some (some w) => some (some ⟨w,false,fun R => (askAny hr R).outcome⟩)
  else none

theorem termination (hw : input o B grid η=true) :
    ∃ r, solve o B grid η=some r := by
  have hc := ((input_test ..).mp hw).2.2
  rw [solve,if_pos hw]
  split
  · exact ⟨_,rfl⟩
  split
  · rename_i h
    rw [broadSolve,if_pos hc] at h
    split at h <;> cases h
  · exact ⟨_,rfl⟩
  exact ⟨_,rfl⟩

theorem absent (hr : solve o B grid η=some none) :
    ∃ a, Basis o a ∧ ¬ ∃ A : Train a, FromRaw D g y₀ α o B A := by
  rw [solve] at hr
  split at hr
  · rename_i hw
    obtain ⟨hc,he,_⟩ := (input_test ..).mp hw
    split at hr
    · cases hr
    split at hr
    · cases hr
    · exact raw_empty D g y₀ α hc he ‹_›
    cases hr
  cases hr

end Kasumi.RawRank
#print axioms Kasumi.RawRank.band_order
#print axioms Kasumi.RawRank.input_test
#print axioms Kasumi.RawRank.termination
#print axioms Kasumi.RawRank.absent
