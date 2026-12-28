import ExtraLowerArea

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
variable {H V : Label h w → ℝ} {A D R T a b : ℝ}

/-- The total excess budget forces every potentially profitable closed
walk to lift without winding and with small enough area. -/
structure Quota (h w : ℕ) (A R T a b D : ℝ) : Prop where
  source : 0 ≤ A
  hor : 0 ≤ R
  ver : 0 ≤ T
  first : 0 < a
  second : 0 < b
  ys : D ≤ a*h
  xs : D ≤ b*w
  size : ∃ u : ℝ, u^2 ≤ R*T*a*b ∧ A*D ≤ 4*(R*b+T*a+2*u)

namespace Quota
variable (B : Quota h w A R T a b D)
include B

omit [NeZero h] [NeZero w] in
theorem small_area {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : a*y + b*x < D) :
    y*x*A/4 ≤ R*y + T*x := by
  have h1 := B.first
  have h2 := B.second
  have h3 := B.hor
  have h4 := B.ver
  rcases eq_or_lt_of_le hx with rfl|hx'
  · simpa using mul_nonneg h3 hy
  obtain ⟨u,hu,hD⟩ := B.size
  have he : 2*u*y*x ≤ R*a*y^2 + T*b*x^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq_nonneg (R*a*y^2-T*b*x^2),
      mul_le_mul_of_nonneg_right hu (show 0 ≤ y^2*x^2 by positivity)]
  have hm := (mul_le_mul_of_nonneg_left hc.le B.source).trans hD
  apply le_of_mul_le_mul_left _ (show 0 < a*y + b*x by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right hm (show 0 ≤ y*x by positivity)]

theorem short_loop (hc : bounded H V A)
    {L : List Dir} {p : Label h w} (hp : Track.finish march p L = p)
    (hk : a*ny L + b*nx L < D) :
    Track.value march (send H V) p L ≤ R*ny L+T*nx L := by
  have ha : 0 ≤ a*ny L := mul_nonneg B.first.le (Nat.cast_nonneg _)
  have hb : 0 ≤ b*nx L := mul_nonneg B.second.le (Nat.cast_nonneg _)
  have h1 : (ny L : ℝ) < h := lt_of_mul_lt_mul_left
    (show a*ny L < a*h by linarith only [B.ys,hk,hb]) B.first.le
  have h2 : (nx L : ℝ) < w := lt_of_mul_lt_mul_left
    (show b*nx L < b*w by linarith only [B.xs,hk,ha]) B.second.le
  obtain ⟨hu,hv⟩ := no_turn (by exact_mod_cast h1) (by exact_mod_cast h2) hp
  refine (area hc B.source p hu hv).trans ?_
  exact B.small_area (Nat.cast_nonneg _) (Nat.cast_nonneg _) hk

end Quota

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Quota.small_area
#print axioms Kasumi.Grid.Extra.Quota.short_loop
