import ExtraLowerRoute

noncomputable section
namespace Kasumi.Grid.Deep
open Finset Real Large Extra Extra.Track
variable {h w : ℕ} [NeZero h] [NeZero w]
variable {H V : Label h w → ℝ} {A X Y R T Q a b D B M z : ℝ}
  {p : Label h w} {L : List Dir} {n : ℕ} {c : Label h w → ℝ}

/-- Adding a uniform current only changes closed walks with vertical winding. -/
def bias (H : Label h w → ℝ) (z : ℝ) (i : Label h w) := H i+z

theorem same_source (hc : bounded H V A) (z : ℝ) : bounded (bias H z) V A := by
  intro y x
  simpa only [bias,add_sub_add_right_eq_sub] using hc y x

theorem pay (H V : Label h w → ℝ) (z : ℝ) (p : Label h w) (L : List Dir) :
    value march (send (bias H z) V) p L =
      value march (send H V) p L + z * (net dy L : ℝ) := by
  induction L generalizing p with
  | nil => simp [value,net]
  | cons d l ih =>
    rw [value,value,net,ih,Int.cast_add]
    cases d <;> simp [send,bias,dy] <;> ring

theorem drift_price (H V : Label h w → ℝ) (hz : |z| ≤ Q)
    (R T a b : ℝ) (p : Label h w) (L : List Dir) :
    value march (reduced (bias H z) V (R+Q) T) p L + (a*ny L+b*nx L) ≤
      value march (reduced H V (R-a) (T-b)) p L := by
  have hy : |(net dy L:ℝ)| ≤ ny L := by
    rw [← Int.cast_abs]
    exact_mod_cast (show |net dy L| ≤ (ny L:ℤ) by
      rw [← Int.natCast_natAbs]
      exact_mod_cast count_net dy L)
  have hb := mul_le_mul hz hy (abs_nonneg _) ((abs_nonneg _).trans hz)
  rw [← abs_mul] at hb
  rw [reduced_sum,reduced_sum,pay]
  linarith only [(abs_le.mp hb).2]

/-- Short loops have the full horizontal toll. Only winding loops
need the reduced toll in the exponential test. -/
structure Transit (h w n : ℕ) (A X Y R T Q a b D B M : ℝ) : Prop where
  bank : Quota h w A (R+Q) T (a+Q) b D
  signQ : 0 ≤ Q
  positive : 0 < a
  first : D ≤ a*h
  length : 0 < n
  start : n ≤ h
  endpt : n ≤ w
  short : n*A ≤ 4*T
  turnH : ((n-2:ℕ):ℝ)*A ≤ 2*(R+Q)
  turnV : ((n-2:ℕ):ℝ)*A ≤ 2*T
  upperH : X-(R-a) ≤ B
  upperV : Y-(T-b) ≤ B
  sign : 0 ≤ B
  bound : D + (n-1:ℝ)*B ≤ 2*M

namespace Transit
variable (r : Transit h w n A X Y R T Q a b D B M)
include r

theorem large (hc : bounded H V A) (he : finish march p L = p)
    (hp : 0 < value march (reduced (bias H z) V (R+Q) T) p L) :
    n ≤ L.length := by
  by_contra! hl
  have ht : ny L+nx L < n := (size_sum L).trans_lt hl
  obtain ⟨hy,hx⟩ := no_turn (by have := r.start; omega) (by have := r.endpt; omega) he
  have h1 : (ny L:ℝ) ≤ n := by exact_mod_cast (show ny L ≤ n by omega)
  have h2 := (mul_le_mul_of_nonneg_right h1 r.bank.source).trans r.short
  have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) (nx L))
  rw [reduced_sum] at hp
  exact not_le_of_gt hp (by linarith only [h3,area (same_source hc z) r.bank.source p hy hx, mul_nonneg r.bank.hor (Nat.cast_nonneg (α:=ℝ) (ny L))])

theorem payment (hc : bounded H V A) (hz : |z| ≤ Q)
    (he : finish march p L = p)
    (hp : 0 < value march (reduced (bias H z) V (R+Q) T) p L) :
    D < value march (reduced H V (R-a) (T-b)) p L := by
  by_cases ht : D ≤ a*ny L+b*nx L
  · linarith only [drift_price H V hz R T a b p L,ht,hp]
  have hl := lt_of_not_ge ht
  have h1 : (ny L:ℝ) < h := lt_of_mul_lt_mul_left (a:=a)
    (by linarith only [r.first,hl,mul_nonneg r.bank.second.le (Nat.cast_nonneg (α:=ℝ) (nx L))]) r.positive.le
  have h2 : (nx L:ℝ) < w := lt_of_mul_lt_mul_left (a:=b)
    (by linarith only [r.bank.xs,hl,mul_nonneg r.positive.le (Nat.cast_nonneg (α:=ℝ) (ny L))]) r.bank.second.le
  obtain ⟨hy,hx⟩ := no_turn (by exact_mod_cast h1) (by exact_mod_cast h2) he
  rw [reduced_sum,pay,hy,Int.cast_zero,mul_zero,add_zero] at hp
  have hh : D ≤ (a+Q)*ny L+b*nx L :=
    le_of_not_gt fun h => not_le_of_gt (sub_pos.mp hp) (r.bank.short_loop hc he h)
  rw [reduced_sum]
  linarith only [hp,hh]

end Transit

end Kasumi.Grid.Deep
#print axioms Kasumi.Grid.Deep.pay
#print axioms Kasumi.Grid.Deep.Transit.large
#print axioms Kasumi.Grid.Deep.Transit.payment
