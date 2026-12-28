import ExtraLowerCorner
import ExtraLowerBill

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Track
variable {H V : Label h w → ℝ} {A D R T a b : ℝ}
  {p : Label h w} {d e : Dir} {L : List Dir} {n : ℕ}
variable {X Y B M : ℝ} {c : Label h w → ℝ}

structure Routing (h w n : ℕ) (A X Y R T a b D B M : ℝ) : Prop where
  quota : Quota h w A R T a b D
  length : 0 < n
  shortH : n*a ≤ D
  shortV : n*b ≤ D
  turnH : ((n-2:ℕ):ℝ)*A ≤ 2*R
  turnV : ((n-2:ℕ):ℝ)*A ≤ 2*T
  upperH : X-(R-a) ≤ B
  upperV : Y-(T-b) ≤ B
  sign : 0 ≤ B
  bound : D + (n-1:ℝ)*B ≤ 2*M

namespace Routing
variable (r : Routing h w n A X Y R T a b D B M)
include r

theorem stop (hc : bounded H V A) (p : Label h w) (L : List Dir)
    (he : finish march p L = p)
    (hp : 0 < value march (reduced H V R T) p L) :
    n ≤ L.length ∧ D < value march (reduced H V (R-a) (T-b)) p L := by
  rw [reduced_sum] at hp ⊢
  have hv : D ≤ a*ny L+b*nx L := le_of_not_gt fun ht =>
    not_lt_of_ge (r.quota.short_loop hc he ht) (sub_pos.mp hp)
  refine ⟨?_, by linarith only [hv,hp]⟩
  by_contra! hl
  have hz : (ny L:ℝ) + nx L < n := by exact_mod_cast ((size_sum L).trans_lt hl)
  rcases le_total a b with h|h
  · linarith only [hv,r.shortV,mul_lt_mul_of_pos_left hz r.quota.second,
      mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (ny L))]
  linarith only [hv,r.shortH,mul_lt_mul_of_pos_left hz r.quota.first,
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (nx L))]

theorem smooth (hc : bounded H V A) (hx : ∀ p, |H p| ≤ X)
    (hy : ∀ p, |V p| ≤ Y) (hn : ∀ p, 0 ≤ c p) (hs : ∑ i, c i ≤ D)
    (hv : Covers H V n A (R-a) (T-b) c) : Nonempty (Adjust H V R T (2*M)) := by
  have he (d : Dir) : ((n-2:ℕ):ℝ)*A ≤ 2*stepFee R T d := by
    cases d <;> simp [stepFee,dy,dx] <;> first | exact r.turnH | exact r.turnV
  have hg (p : Label h w) (d : Dir) : reduced H V (R-a) (T-b) p d ≤ B := by
    cases d <;> simp [reduced,send,stepFee,dy,dx]
    · linarith only [r.upperH,(abs_le.mp (hx p)).2]
    · linarith only [r.upperH,(abs_le.mp (hx (p.1-1,p.2))).1]
    · linarith only [r.upperV,(abs_le.mp (hy p)).1]
    linarith only [r.upperV,(abs_le.mp (hy (p.1,p.2-1))).2]
  have hfg (p : Label h w) (d : Dir) :
      reduced H V R T p d ≤ reduced H V (R-a) (T-b) p d := by
    unfold reduced stepFee
    linarith only [mul_nonneg r.quota.first.le (Nat.cast_nonneg (α:=ℝ) (dy d).natAbs),
      mul_nonneg r.quota.second.le (Nat.cast_nonneg (α:=ℝ) (dx d).natAbs)]
  obtain ⟨ψ,hψ,hφ⟩ := capped (windows hc r.quota.source he hv) hn hs r.length
    hg r.sign hfg (r.stop hc) r.bound
  refine ⟨⟨ψ,by simpa using hψ,?_,?_⟩⟩
  · intro y x
    have hu := hφ (y,x) .N
    have hv := hφ (y+1,x) .S
    simp [reduced,march,stepFee,send,dy,dx] at hu hv
    rw [abs_le]
    constructor <;> linarith only [hu,hv]
  intro y x
  have hu := hφ (y,x) .E
  have hv := hφ (y,x+1) .W
  simp [reduced,march,stepFee,send,dy,dx] at hu hv
  rw [abs_le]
  constructor <;> linarith only [hu,hv]

end Routing

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Routing.stop
#print axioms Kasumi.Grid.Extra.Routing.smooth
