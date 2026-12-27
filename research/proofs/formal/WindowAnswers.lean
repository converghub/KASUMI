import WindowObservation
import RealCenterThreshold
import RawRankPrecision

/-! The same observations support both an unconstrained and a realizable
target. The two decisions may differ for nested intervals. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Fiber
variable {U V : List ℝ} {B : List Span} {l u : ℚ}
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y : ℝ}
variable {m n : ℕ} {I : Span}
open BuriedFV
variable {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {δ : ℚ} {t : Summary}

theorem answers (hc : Sound B) (he : o.n=B.length)
    (hr : broadSolve (plain o) (testsFor o B) grid η=some (some r)) :
    ∃ a, Basis o a ∧ r.finding.yes=true ∧
    Guarantee D g y₀ α L hL (plain o) grid η r (FromRaw (a:=a) D g y₀ α o B) ∧
    ∀ R : ℚ, Classification (Attain D g y₀ α L hL (FromRaw (a:=a) D g y₀ α o B)
        (qSteps (course o grid))) R (askAny hr R).outcome ∧
      Classification (RealCenter.Physical D g y₀ α L hL (FromRaw (a:=a) D g y₀ α o B)
        (qSteps (course o grid))) R (RealCenter.query hr R) := by
  obtain ⟨a,h,hy,hg,ht⟩ := broad_targets D g y₀ α L hL hr
  refine ⟨a,lift_basis h,hy,?_⟩
  rw [←raw_fit D g y₀ α (lift_basis h) hc he]
  obtain ⟨A,ha⟩ := hg.consistent.mp hy
  obtain ⟨l,u,hw⟩ := extrema_of D g y₀ α h ha
  refine ⟨hg,fun R => ⟨ht R,?_⟩⟩
  exact RealCenter.physical_decision D g y₀ α L hL h hw hg.schedule hg.time hr R

theorem refine_report (hc : Sound B) (he : o.n=B.length)
    (hr : broadSolve (plain o) (testsFor o B) grid η=some (some r))
    (hq : tightenAny hr R=some (δ,t)) :
    0<δ ∧ δ≤η ∧ t.joint<R ∧
      ∃ a, Basis o a ∧ t.finding.yes=true ∧
      Guarantee D g y₀ α L hL (plain o) grid δ t (FromRaw (a:=a) D g y₀ α o B) := by
  obtain ⟨hp,hm,hv,hu⟩ := tighten_any_spec hr hq
  obtain ⟨a,h,hy,hg,_⟩ := answers D g y₀ α L hL hc he hv
  exact ⟨hp,hm,hu,a,h,hy,hg⟩

end Kasumi.Window
#print axioms Kasumi.Window.answers
#print axioms Kasumi.Window.refine_report
