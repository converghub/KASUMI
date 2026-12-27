import BalancedSpread

/-! The excess of the pooled variance is an exact factor for any smooth signed response, and it vanishes only at the centred cosine pair. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

variable (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (hd : orientation S T N=amplitude b N) (hm : mean S=midpoint b)
include hn hp hb hd hm

theorem lower_spread : span b^2/2≤variance S T := by
  rw [←pooled_variance b hn,variance,variance,hm,cosine_mean b hn,ring_count,hp.left]
  have hv := squares hn hp hb hd hm
  exact sub_le_sub_right (div_le_div_of_nonneg_right (add_le_add hv.1 hv.2) (by positivity)) _

theorem variance_iff :
    variance S T=span b^2/2 ↔
      S.points.Perm (ringTrain b N 0).points ∧ T.points.Perm (ringTrain b N Real.pi).points := by
  rw [←pooled_variance b hn,variance,variance,hm,cosine_mean b hn,ring_count,hp.left,
    sub_left_inj,div_left_inj' (by positivity : 2*(N:ℝ)≠0)]
  constructor
  · intro he
    have hstrict : StrictMono (fun z : ℝ => 2*z) :=
      fun _ _ hk => mul_lt_mul_of_pos_left hk two_pos
    apply exact_only hn hp hb hd hm regular_quad regular_quad _ he.symm
    intro a A B hq _ q hx hy
    exact add_pos (strict_force hx hstrict (by rw [hq.left];omega))
      (strict_force hy hstrict (by rw [hq.right];omega))
  rintro ⟨hs,ht⟩
  exact congrArg₂ (fun x y : ℝ => x+y) ((hs.map (fun z => z^2)).sum_eq) ((ht.map (fun z => z^2)).sum_eq)

theorem variance_remainder (hl : a.lo≤b.lo) (hh : b.hi≤a.hi) (h : Smooth a (N+3) D) :
    ∃ z, Admits a z ∧ diff D S T-extremum b N D=
      ((N:ℝ)+2)/2*amplitude b N*(variance S T-span b^2/2)*D (N+2) z := by
  let A := rebase (ringTrain b N 0) a hl hh
  let B := rebase (ringTrain b N Real.pi) a hl hh
  have hq : Pair N A B := widen (pair_ring b hn) hl hh
  have ho : ∀ s, truncated A B (N+1) s≤truncated S T (N+1) s := integrated_order hn hp hb hd hm
  have hd' : orientation S T N=orientation A B N := hd.trans (cosine_oriented hb hn).symm
  have hm' : mean S=mean A := hm.trans (cosine_mean b hn 0).symm
  obtain ⟨z,hz,he⟩ := compare_curvature h hn hp hq hd' hm' ho
  have hv := variance_area hn hp hq hd' hm'
  rw [hd,show variance A B=span b^2/2 from pooled_variance b hn] at hv
  refine ⟨z,hz,?_⟩
  change diff D S T-diff D A B=_
  rw [he]
  linear_combination ((N:ℝ)+2)/2*D (N+2) z*hv

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.lower_spread
#print axioms Kasumi.Buried.Moment.Balanced.variance_iff
#print axioms Kasumi.Buried.Moment.Balanced.variance_remainder
