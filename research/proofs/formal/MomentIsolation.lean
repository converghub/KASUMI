import MomentReciprocal

/-! Coincidence of the first moments with their extremal value forces equality of both multisets. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

theorem isolated (hn : 2≤N) (hp : Pair N S T) (hg : inverse T ≤ inverse S)
    (hl : b.lo=a.lo) (hb : b.lo<b.hi) (hh : b.hi≤a.hi)
    (hm : |lastGap N S T|=amplitude b N) :
    mean S=midpoint b ↔ S.points.Perm (ringTrain b N 0).points ∧
      T.points.Perm (ringTrain b N Real.pi).points := by
  constructor
  · intro he
    obtain ⟨y,_,hy⟩ := fixed_moment (pole_smooth a _) hn hp hg hl hb hh hm
    rw [he,sub_self,mul_zero,zero_mul] at hy
    exact (noisy_iff (classic a N) hl hb hn hp hm.le).mp (sub_eq_zero.mp hy).symm
  rintro ⟨hs,_⟩
  rw [←cosine_mean b hn 0,mean,mean,hs.length_eq,powers,powers]
  exact congrArg (fun z : ℝ => z/((ringTrain b N 0).points.length:ℝ))
    (hs.map (fun x => x^1)).sum_eq

theorem length_bound (hn : 2≤N) (hp : Pair N S T) (ha : a.lo<a.hi) :
    |lastGap N S T|≤amplitude a N := by
  have he (A B : Train a) (hq : Pair N A B) (hg : inverse B ≤ inverse A) :
      |lastGap N A B|≤amplitude a N := by
    have h := (stochastic hn hq hg rfl ha le_rfl (.inr rfl) a.hi).2
    rwa [trunc_full hq le_rfl,trunc_full (pair_ring a hn) le_rfl,oriented hn hq hg,
      cosine_oriented ha hn] at h
  rcases le_total (inverse T) (inverse S) with h|h
  · exact he _ _ hp h
  rw [lastGap,abs_sub_comm]
  exact he _ _ (swapped hp) h

theorem oriented_abs (hn : 2≤N) (hp : Pair N S T) (ha : a.lo<a.hi)
    (h : Smooth a (N+1) D) (hd : ∀ z, Admits a z → 0≤D N z)
    (hg : inverse T ≤ inverse S) :
    0 ≤ diff D S T := by
  rw [peano hn hp h]
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg a.valid
    (fun s hs => mul_nonneg (hd s hs) (density_nonneg ha hn hp hg s))

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.isolated
#print axioms Kasumi.Buried.Moment.length_bound
#print axioms Kasumi.Buried.Moment.oriented_abs
