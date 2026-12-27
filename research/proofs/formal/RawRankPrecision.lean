import RawRankRealizable

/-! Six-entry estimates, certified simultaneous loss and an exact minimax decision based on the received raw intervals. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}
open BuriedFV
variable {B : List Span} {rs : List Cut} {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {δ : ℚ} {t : Summary}

theorem live (hc : Chain B) (he : o.n=B.length)
    (hr : broadSolve (plain o) (evidence (plain o) (cuts B)) grid η=some (some r)) :
    ∃ a, Basis o a ∧ r.finding.yes=true ∧
    Guarantee D g y₀ α L hL (plain o) grid η r (FromRaw (a:=a) D g y₀ α o B) ∧
    ∀ R : ℚ, Classification (Attain D g y₀ α L hL (FromRaw (a:=a) D g y₀ α o B)
        (qSteps (course o grid))) R (askAny hr R).outcome ∧
      Classification (RealCenter.Physical D g y₀ α L hL (FromRaw (a:=a) D g y₀ α o B)
        (qSteps (course o grid))) R (askAny hr R).outcome := by
  obtain ⟨a,h,hy,hg,ht⟩ := broad_targets D g y₀ α L hL hr
  refine ⟨a,lift_basis h,hy,?_⟩
  rw [←exact_raw D g y₀ α (lift_basis h) hc he]
  obtain ⟨A,ha⟩ := hg.consistent.mp hy
  obtain ⟨l,u,hw⟩ := extrema_of D g y₀ α h ha
  refine ⟨hg,fun R => ⟨ht R,?_⟩⟩
  have hv := funext fun K => propext (no_penalty D g y₀ α L hL h hw hg.schedule K)
  change Classification (RealCenter.Physical D g y₀ α L hL _ (qSteps (course (plain o) grid))) _ _
  rw [hv]
  exact ht R

theorem refine_raw (hc : Chain B) (he : o.n=B.length)
    (hr : broadSolve (plain o) (evidence (plain o) (cuts B)) grid η=some (some r))
    (hq : tightenAny hr R=some (δ,t)) :
    0<δ ∧ δ≤η ∧ t.joint<R ∧
      ∃ a, Basis o a ∧ t.finding.yes=true ∧
      Guarantee D g y₀ α L hL (plain o) grid δ t (FromRaw (a:=a) D g y₀ α o B) := by
  obtain ⟨hp,hm,hv,hu⟩ := tighten_any_spec hr hq
  obtain ⟨a,h,hy,hg,_⟩ := live D g y₀ α L hL hc he hv
  exact ⟨hp,hm,hu,a,h,hy,hg⟩

end Kasumi.RawRank
#print axioms Kasumi.RawRank.live
#print axioms Kasumi.RawRank.refine_raw
