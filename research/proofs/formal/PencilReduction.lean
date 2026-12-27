import PencilCompact

/-! Replace any nontrivial experiment pair by another one with the same K prescribed moments and the same signed Nth difference. The test response can only increase. -/
noncomputable section
namespace Kasumi.Buried.Moment.Pencil
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

theorem reduce (hn : 2≤N) (hp : Pair N S T) (hd : offset S T≠0) (hk : K≤N)
    (hc : Chain a (N+K+1) D) (hm : StrictAntiOn (D (N+K)) (Ioo a.lo a.hi)) :
    ∃ A B : Train a, Layer N K S T A B ∧ small (N+K) A B ∧ diff D S T≤diff D A B := by
  obtain ⟨A,B,hq,hw,hg⟩ := maximum hn hp hd hk hc
  exact ⟨A,B,hq,size_bound hn hq.pair (hq.same ▸ hd) hk hc hm hw,hg⟩

theorem simplify (hn : 2≤N) (hp : Pair N S T) (hd : offset S T≠0) (hk : K≤N) :
    ∃ A B : Train a, Layer N K S T A B ∧ small (N+K) A B ∧
    inverse S-inverse T ≤ inverse A-inverse B := by
  simpa only [pole_diff] using reduce hn hp hd hk (pole_chain a _) (pole_anti a _)

theorem offset_zero (hp : Pair N S T) (hd : offset S T=0) : inverse S=inverse T := by
  have he := difference hp
  rw [hd,map_zero,add_zero] at he
  exact inverse_eq he.symm

theorem same_gap (hn : 0<N) (hp : Pair N S T) (hq : Layer N K S T A B) :
    lastGap N S T=lastGap N A B := by
  have h : orientation S T N=orientation A B N := by
    rw [←offset_gap hn hp,←offset_gap hn hq.pair,hq.same]
  exact mul_left_cancel₀ (by norm_num : (-1:ℝ)^N≠0) h

end Kasumi.Buried.Moment.Pencil
#print axioms Kasumi.Buried.Moment.Pencil.reduce
#print axioms Kasumi.Buried.Moment.Pencil.simplify
#print axioms Kasumi.Buried.Moment.Pencil.offset_zero
#print axioms Kasumi.Buried.Moment.Pencil.same_gap
