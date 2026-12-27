import RawRankObservation
import RealCenterExtremal

/-! For rank observations the optimal loss can always be realized by the exact six entries of a compatible pressure train. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}
open BuriedFV
variable {B : List Span} {rs : List Cut} {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {l u : ℝ} {H : List ℝ}

theorem monotone_span (o : PressureScan.Data) (rs : List Cut) :
    RightWay (matrices o) (evidence o rs) := by
  intro b hb x _ y _ hxy
  rw [evidence,List.mem_singleton] at hb
  simp [hb,spanBand,Fiber.E,hxy]

theorem convex_span (he : Extremes o (evidence o rs) l u) (hx : x∈Set.Icc l u) :
    Legal (matrices o) (evidence o rs) (limitsQ o) x :=
  ⟨⟨he.lower.legal.1.1.trans hx.1,hx.2.trans he.upper.legal.1.2⟩,
    convexity (monotone_span o rs) he.lower.legal.2 he.upper.legal.2 hx⟩

theorem harmonic_in (hl : 0<l) (hu : l≤u) :
    RealCenter.harmonic l u∈Set.Icc l u := by
  have hp : 0<u := hl.trans_le hu
  rw [RealCenter.harmonic,Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hu hl.le],
    by nlinarith only [mul_le_mul_of_nonneg_right hu hp.le]⟩

theorem harmonic_heat (hl : 0<l) (hu : l≤u) (t : ℝ) :
    valueAt o a t (RealCenter.harmonic l u)=best o a t l u := by
  have hp : 0<u := hl.trans_le hu
  unfold valueAt RealCenter.harmonic best
  unfold valueAt Hermite.heat
  field_simp
  ring

theorem no_penalty (h : Basis o a) (he : Extremes o (evidence o rs) l u)
    (w : Schedule a H) (K : ℝ) :
    RealCenter.Physical D g y₀ α L hL (Conforms (a:=a) D g y₀ α o (evidence o rs)) H K ↔
      Attain D g y₀ α L hL (Conforms (a:=a) D g y₀ α o (evidence o rs)) H K := by
  have hl := (broad_factor h he (allowed_time w).1).1
  have hu := ordered he
  constructor
  · rintro ⟨U,_,hu⟩
    exact ⟨_,hu⟩
  rw [nonlinear_optimal D g y₀ α L hL h he w,RealCenter.feasible_cost D g y₀ α L hL h he w]
  intro hr
  refine ⟨_,convex_span he (harmonic_in hl hu),?_⟩
  rwa [RealCenter.price,harmonic_heat hl hu,sub_self,abs_zero,add_zero]

end Kasumi.RawRank
#print axioms Kasumi.RawRank.monotone_span
#print axioms Kasumi.RawRank.convex_span
#print axioms Kasumi.RawRank.harmonic_in
#print axioms Kasumi.RawRank.harmonic_heat
#print axioms Kasumi.RawRank.no_penalty
