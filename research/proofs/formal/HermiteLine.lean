import HermiteInterval

/-! Although Newton sums are nonlinear in general, the whole localized Hermite test stops just before the first quadratic dependence on the last coefficient. -/
noncomputable section
namespace Kasumi.Buried.Hermite
open Finset
open scoped ComplexConjugate
variable {N : ℕ} (v : ℕ → ℝ) (r c d : ℝ)

def put (N : ℕ) (v : ℕ → ℝ) (c : ℝ) (k : ℕ) :=
  if k < N then v k else if k = N then c else 0

def mix (r c d : ℝ) := (1-r)*c+r*d

theorem fixed (k : ℕ) (hk : k < N) : put N v c k = v k := if_pos hk

theorem final (N : ℕ) : put N v c N = c := by simp [put]

theorem monic (hv : v 0=1) (hn : 0 < N) : Normal N (put N v c) := by
  refine ⟨(fixed v c 0 hn).trans hv, fun j hj => ?_⟩
  simp [put,hj.ne',not_lt.mpr hj.le]

theorem constant_moments (k : ℕ) (hk : k < N) :
    moments N (put N v c) k = moments N v k := initial (fixed v c) k hk

theorem mix_const (x : ℝ) : mix r x x = x := by unfold mix; ring

theorem put_linear (N k : ℕ) :
    put N v (mix r c d) k = mix r (put N v c k) (put N v d k) := by
  unfold put
  split_ifs <;> simp [mix_const]

theorem sum_mix {s : Finset ℕ} (X Y : ℕ → ℝ) :
    ∑ i ∈ s, mix r (X i) (Y i) = mix r (∑ i ∈ s, X i) (∑ i ∈ s, Y i) := by
  simp only [mix,mul_sum,sum_add_distrib]

theorem times_mix (x : ℝ) : x*mix r c d=mix r (x*c) (x*d) := by unfold mix; ring

theorem sub_mix (x y : ℝ) : mix r x y-mix r c d=mix r (x-c) (y-d) := by unfold mix; ring

theorem prefix_linear (k : ℕ) (hk : k < 2*N) :
    moments N (put N v (mix r c d)) k =
      mix r (moments N (put N v c) k) (moments N (put N v d) k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [moments,moments,moments,mix_const]
    | succ k =>
      rw [moments,moments,moments,put_linear,times_mix,←sub_mix,←sum_mix]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      by_cases h : i+1 < N
      · rw [fixed _ _ _ h,fixed _ _ _ h,fixed _ _ _ h,ih (k-i) (by omega) (by omega)]
        unfold mix
        ring
      have hm : k-i < N := by omega
      rw [constant_moments _ _ _ hm,constant_moments _ _ _ hm,constant_moments _ _ _ hm,
        put_linear,times_mix]

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.fixed
#print axioms Kasumi.Buried.Hermite.final
#print axioms Kasumi.Buried.Hermite.monic
#print axioms Kasumi.Buried.Hermite.constant_moments
#print axioms Kasumi.Buried.Hermite.mix_const
#print axioms Kasumi.Buried.Hermite.put_linear
#print axioms Kasumi.Buried.Hermite.sum_mix
#print axioms Kasumi.Buried.Hermite.times_mix
#print axioms Kasumi.Buried.Hermite.sub_mix
#print axioms Kasumi.Buried.Hermite.prefix_linear
