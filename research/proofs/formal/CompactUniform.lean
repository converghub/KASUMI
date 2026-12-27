import CompactSharp

/-! The dimension-independent constant 10/7 cannot be decreased for this rational compactification and all pressure widths. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}

theorem remainder (N : ℕ) :
    10/7 - slope0 (R:=ℝ) N/lens N =
    (60*(N:ℝ)^2+75)/(7*(14*(N:ℝ)^4+20*(N:ℝ)^2+11)) := by
  rw [slope0,lens];field_simp;ring

theorem almost (hn : 1≤N) :
    10/7 - slope0 (R:=ℝ) N/lens N < 2/(N:ℝ)^2 := by
  have hx : 1≤(N:ℝ) := by exact_mod_cast hn
  have hq : 0<(N:ℝ) := by linarith
  rw [remainder,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ((N:ℝ)^2)]

theorem universal (r : ℝ) :
    (∀ n : ℕ, 2≤n → ∀ x y : ℝ, 0≤x → x≤y → 4*n/result x n-4*n/result y n ≤
      r*(1/(1+lens n*x)-1/(1+lens n*y))) ↔ 10/7≤r := by
  refine ⟨fun h => ?_,fun h n hn => (least (by omega : 0<n) r).mpr ((factor n).le.trans h)⟩
  by_contra! hr
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (2/(10/7-r)))
  have h₂ : (2:ℝ)<n := (le_max_left _ _).trans_lt hn
  have h₃ := (le_max_right _ _).trans_lt hn
  have h₄ : 2≤n := by exact_mod_cast h₂.le
  have h₅ := (least (by omega : 0<n) r).mp (h n h₄)
  have h₆ := almost (by omega : 1≤n)
  have h₇ : (2:ℝ)/n^2 < 10/7-r := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by linarith only [hr])] at h₃
    nlinarith [mul_nonneg (show 0≤10/7-r by linarith) (show 0≤(n:ℝ)^2-n by nlinarith)]
  linarith only [h₅,h₆,h₇]

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.remainder
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.almost
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.universal
