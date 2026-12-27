import RawRankCertificate

/-! When the exact minimax price is positive it also gives a budget for computing a rational optimal report. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}
open BuriedFV
variable {B : List Span} {rs : List Cut} {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {J : Span} {S : List Band}

abbrev rawSpan (o : PressureScan.Data) (B : List Span) := bundle (plain o) (cuts B)

theorem fast_raw (hc : Chain B) (he : o.n=B.length)
    (hw : ready (plain o) grid η=true) (hv : validate (plain o) (rawSpan o B)=true) :
    let r := emit (plain o) (rawSpan o B) grid η
    ∃ a, Basis o a ∧ r.finding.yes=true ∧
      Guarantee D g y₀ α L hL (plain o) grid η r (FromRaw (a:=a) D g y₀ α o B) ∧
      (η≤2*r.heatRadius → r.joint=r.heatRadius) ∧
      ∀ K : ℝ, (Attain D g y₀ α L hL (FromRaw (a:=a) D g y₀ α o B)
        (qSteps (course o grid)) K ↔ (r.heatRadius:ℝ)≤K) ∧
      (RealCenter.Physical D g y₀ α L hL (FromRaw (a:=a) D g y₀ α o B)
        (qSteps (course o grid)) K ↔ (r.heatRadius:ℝ)≤K) := by
  obtain ⟨a,h⟩ := endpoint hw hv
  change Endpoint (plain o) (evidence (plain o) (cuts B)) _ _ _ _ at h
  refine ⟨a,lift_basis h.base,rfl,?_⟩
  rw [←exact_raw D g y₀ α (lift_basis h.base) hc he]
  have ht := computed_price D g y₀ α L hL h
  exact ⟨guaranteed D g y₀ α L hL h,sharp_report h,fun K =>
    ⟨ht K,(no_penalty D g y₀ α L hL h.base h.ends h.integrator.schedule K).trans (ht K)⟩⟩

def precision (o : PressureScan.Data) (J : Span) (η : ℚ) : ℚ :=
  let e := rad (endHeat o J)
  if 0<e then min η (2*e) else η

theorem precision_ok (hp : 0<η) (o : PressureScan.Data) (J : Span) :
    0<precision o J η ∧ precision o J η≤η ∧
      (0<rad (endHeat o J) → precision o J η≤2*rad (endHeat o J)) := by
  simp only [precision]
  split
  · exact ⟨lt_min hp (by positivity),min_le_left _ _,fun _ => min_le_right _ _⟩
  rename_i h
  exact ⟨hp,le_rfl,fun hc => (h hc).elim⟩

theorem scaled_ready (hw : ready o grid η=true) (J : Span) : ready o grid (precision o J η)=true := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,hp,h₆,h₇⟩ := of_decide_eq_true hw
  exact decide_eq_true ⟨h₁,h₂,h₃,h₄,h₅,(precision_ok hp o J).1,h₆,h₇⟩

def selected (o : PressureScan.Data) (B : List Span) (grid : List ℚ) (η : ℚ) :=
  let d := plain o
  let J := rawSpan o B
  emit d J grid (precision d J η)

theorem sharp_selected (hw : ready (plain o) grid η=true)
    (hv : validate (plain o) (rawSpan o B)=true)
    (hp : 0<(selected o B grid η).heatRadius) :
    (selected o B grid η).joint=(selected o B grid η).heatRadius := by
  obtain ⟨a,h⟩ := endpoint (scaled_ready hw _) hv
  have h₀ := (of_decide_eq_true hw).2.2.2.2.2.1
  exact sharp_report h ((precision_ok h₀ _ _).2.2 hp)

end Kasumi.RawRank
#print axioms Kasumi.RawRank.fast_raw
#print axioms Kasumi.RawRank.precision_ok
#print axioms Kasumi.RawRank.scaled_ready
#print axioms Kasumi.RawRank.sharp_selected
