import RawRankDigital

/-! The actual output, all exact threshold comparisons, simultaneous loss and the realizability constraint share one specification. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}
open BuriedFV
variable {B : List Span} {rs : List Cut} {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {J : Span} {S : List Band}

def Proven (o : PressureScan.Data) (B : List Span) (grid : List ℚ) (η : ℚ) (z : Answer) :=
  ∃ (a : Buried.Range) (δ : ℚ), Basis o a ∧ z.data.finding.yes=true ∧ 0<δ ∧ δ≤η ∧
    Guarantee D g y₀ α L hL (plain o) grid δ z.data (FromRaw (a:=a) D g y₀ α o B) ∧
    (z.direct=true → 0<z.data.heatRadius → z.data.joint=z.data.heatRadius) ∧
    ∀ R : ℚ, Classification (Attain D g y₀ α L hL (FromRaw (a:=a) D g y₀ α o B)
        (qSteps (course o grid))) R (z.ask R) ∧
      Classification (RealCenter.Physical D g y₀ α L hL (FromRaw (a:=a) D g y₀ α o B)
        (qSteps (course o grid))) R (z.ask R)

theorem direct_ok (hw : input o B grid η=true)
    (hv : validate (plain o) (rawSpan o B)=true) :
    Proven D g y₀ α L hL o B grid η (viaCorners o B grid η) := by
  obtain ⟨hc,he,ht⟩ := (input_test ..).mp hw
  have h₀ := (of_decide_eq_true ht).2.2.2.2.2.1
  obtain ⟨hd,hm,_⟩ := precision_ok h₀ (plain o) (rawSpan o B)
  obtain ⟨a,h,hy,hg,_,hk⟩ := fast_raw D g y₀ α L hL hc he (scaled_ready ht _) hv
  refine ⟨a,_,h,hy,hd,hm,hg,fun _ => sharp_selected ht hv,fun R => ?_⟩
  have ho := comparisons (selected o B grid η) R
  exact ⟨order_facts (fun K => (hk K).1) ho,order_facts (fun K => (hk K).2) ho⟩

theorem verified {z : Answer} (hr : solve o B grid η=some (some z)) :
    Proven D g y₀ α L hL o B grid η z := by
  rw [solve] at hr
  split at hr
  · rename_i hw
    split at hr
    · obtain rfl := Option.some.inj (Option.some.inj hr)
      exact direct_ok D g y₀ α L hL hw ‹_›
    obtain ⟨hc,he,ht⟩ := (input_test ..).mp hw
    split at hr
    · cases hr
    · cases hr
    rename_i w hv
    obtain rfl := Option.some.inj (Option.some.inj hr)
    obtain ⟨a,h,hy,hg,ht'⟩ := live D g y₀ α L hL hc he hv
    exact ⟨a,η,h,hy,(of_decide_eq_true ht).2.2.2.2.2.1,le_rfl,hg,
      (fun hf => by cases hf),ht'⟩
  cases hr

end Kasumi.RawRank
#print axioms Kasumi.RawRank.direct_ok
#print axioms Kasumi.RawRank.verified
