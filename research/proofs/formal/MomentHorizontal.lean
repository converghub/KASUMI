import MomentMeanValue

/-! An exact remainder formula at fixed signed moment. The derivative has no sign or monotonicity requirement. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

open intervalIntegral

theorem horizontal (h : Smooth a (N+2) D) (hn : 2≤N)
    (hp : Pair N S T) (hu : Pair N A B)
    (he : orientation S T N=orientation A B N)
    (ho : ∀ s, truncated S T N s ≤ truncated A B N s) :
    ∃ z, Admits a z ∧ diff D A B-diff D S T=
      ((N:ℝ)+1)*orientation S T N*(mean S-mean A)*D (N+1) z := by
  have hc := h.cont (N+1) (by omega)
  have hg := (rho_cont A B N).sub (rho_cont S T N)
  obtain ⟨z,hz,ht⟩ := average (a:=a) hc hg (fun s => sub_nonneg.mpr (ho s))
  have hh (X Y : Train a) := (hc.mul (rho_cont X Y N).continuousOn).intervalIntegrable_of_Icc
    (μ:=MeasureTheory.volume) a.valid
  simp only [Pi.sub_apply,mul_sub] at ht
  rw [integral_sub (hh A B) (hh S T),
    integral_sub ((rho_cont A B N).intervalIntegrable _ _) ((rho_cont S T N).intervalIntegrable _ _),
    total_area hn hu,total_area hn hp,he] at ht
  refine ⟨z,hz,?_⟩
  rw [endpoint hn hp h,endpoint hn hu h,he]
  linear_combination ((N:ℝ)+1)*ht

theorem fixed_moment (h : Smooth a (N+2) D) (hn : 2≤N) (hp : Pair N S T)
    (hg : inverse T ≤ inverse S) (hl : b.lo=a.lo) (hb : b.lo<b.hi) (hh : b.hi≤a.hi)
    (hm : |lastGap N S T|=amplitude b N) :
    ∃ z, Admits a z ∧ extremum b N D-diff D S T=
      ((N:ℝ)+1)*|lastGap N S T| *(mean S-midpoint b)*D (N+1) z := by
  rw [←cosine_mean b hn 0,←oriented hn hp hg]
  exact horizontal h hn hp (widen (b:=a) (pair_ring b hn) hl.ge hh)
    (((oriented hn hp hg).trans hm).trans (cosine_oriented hb hn).symm)
    (fun s => (stochastic hn hp hg hl hb hh (.inl hm.le) s).2)

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.horizontal
#print axioms Kasumi.Buried.Moment.fixed_moment
