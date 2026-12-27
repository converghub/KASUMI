import CompactBend
import CompactFactors

/-! The transfer denominator and its first derivative are both log concave on the closed positive half-line. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}

def D (N : ℕ) := series N (entries N)
def D1 (N : ℕ) := series N (tilt (entries N))
def D2 (N : ℕ) := series N (tilt (tilt (entries N)))

theorem expanded (N : ℕ) (x : ℝ) : D N x=result x N := (polynomial N x).symm

theorem shaped (hn : 0<N) : Shape (D N) (D1 N) (D2 N) := by
  have ht : End N (entries N) := fun _ h => limit_coef h
  have hg (x : ℝ) (hx : 0≤x) : 0<D1 N x :=
    positive_series (f:=tilt (entries N)) (fun i => mul_nonneg (by positivity) (Nat.cast_nonneg _))
      (by rw [linear hn];exact mul_pos (by positivity) (slope_pos N)) N hx
  refine ⟨fun _ hx => positive_series (f:=entries N) (fun _ => Nat.cast_nonneg _)
    (by rw [entry_zero];positivity) N hx,hg,fun _ _ => step ht _,
    fun _ _ => step (vanish ht) _,fun x hx =>
      delta_pos (hg x hx) (concave (sequence hn) ht hx),fun x hx => ?_⟩
  refine ⟨_,step (vanish (vanish ht)) x,?_⟩
  have he := concave (shift_ultra (sequence hn)) (vanish ht) hx
  unfold D1 D2
  linarith only [he,sq_nonneg (series N (tilt (tilt (entries N))) x)]

theorem origin (hn : 0<N) : bend (D N) (D1 N) (D2 N) 0=1/lens N := by
  have hs := lens_pos N
  have hd : delta (D N 0) (D1 N 0) (D2 N 0)=2*D N 0*D1 N 0*lens N := by
    rw [delta,←ratio_of_rates,D,D1,D2,at_zero,at_zero,at_zero,entry_zero,linear hn,
      quadratic hn]
    ring
  have h₁ := (shaped hn).forward 0 le_rfl
  have h₂ := (shaped hn).rises 0 le_rfl
  rw [bend,hd,sub_zero];field_simp

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.expanded
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.shaped
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.origin
