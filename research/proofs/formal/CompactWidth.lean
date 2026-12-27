import CompactMap
import CompactTail

/-! Every compact interval of depth width h has normalized gap width strictly controlled by 10 h / 7, even across collapse. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}

theorem scaled_gap (N : ℕ) (hB : 0<B) (hx : 0<x) :
    B*heatGap N B x=4*N/result (B/x) N := by
  rw [homogeneous hx.ne',←mul_div_assoc,mul_div_mul_left _ _ hB.ne']

theorem bound (hn : 0<N) (hB : 0<B) (hx : 0≤x) (hxy : x≤y) :
    B*(heatGap N B y-heatGap N B x) ≤ slope0 (R:=ℝ) N/lens N*
      (shrink N B y-shrink N B x) := by
  by_cases he : x=y
  · rw [he,sub_self,sub_self,mul_zero,mul_zero]
  have hy := hx.trans_lt (lt_of_le_of_ne hxy he)
  rw [mul_sub,scaled_gap N hB hy,nonzero N hy.ne']
  rcases hx.eq_or_lt with h|h
  · rw [←h,heatGap,zero_pow hn.ne',mul_zero,zero_div,mul_zero,sub_zero,shrink,zero_div,sub_zero]
    exact unbounded_end hn (by positivity)
  rw [scaled_gap N hB h,nonzero N h.ne']
  exact envelope hn (by positivity) (div_le_div_of_nonneg_left hB.le h hxy)

theorem distance (hn : 0<N) (hB : 0<B) (hx : 0≤x) (hxy : x≤y) :
    heatGap N B y-heatGap N B x ≤ 10/7*(shrink N B y-shrink N B x)/B := by
  rw [le_div_iff₀ hB,mul_comm]
  exact (bound hn hB hx hxy).trans (mul_le_mul_of_nonneg_right (factor N).le
    (sub_nonneg.mpr ((up N hB).monotoneOn (Set.mem_Ici.mpr hx)
      (Set.mem_Ici.mpr (hx.trans hxy)) hxy)))

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.scaled_gap
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.bound
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.distance
