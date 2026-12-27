import PencilSupport

noncomputable section
namespace Kasumi.Buried.Moment.Pencil
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

theorem compact (K : ℕ) (S T : Train a) (N : ℕ) : IsCompact (layer K S T N) := by
  let Z := fun i : Fin (N+K) => {r : Coords N | constraint signs i r=lastGap (i.val+1) S T}
  have h : layer K S T N=feasible a signs (N-1) ∩ ⋂ i, Z i := by
    ext x;simp only [layer,Set.mem_inter_iff,Z,Set.mem_iInter,Set.mem_setOf_eq]
  rw [h]
  apply (compact_domain ..).inter_right
  apply isClosed_iInter
  intro i
  exact isClosed_eq (Balanced.w_cont _ (continuous_id.pow _)) continuous_const

theorem self (hp : Pair N S T) (K : ℕ) : Layer N K S T S T := ⟨hp,rfl,fun _ _ => rfl⟩

theorem chain (h : Layer N K S T A B) (h' : Layer N K A B R W) :
    Layer N K S T R W :=
  ⟨h'.pair,h.same.trans h'.same,fun i hi => (h.fixed i hi).trans (h'.fixed i hi)⟩

theorem reverse (hp : Pair N S T) (h : Layer N K S T A B) :
    Layer N K A B S T :=
  ⟨hp,h.same.symm,fun i hi => (h.fixed i hi).symm⟩

theorem maximum (hn : 2≤N) (hp : Pair N S T) (hd : offset S T≠0) (hk : K≤N)
    (hc : Chain a (N+K+1) D) :
    ∃ A B : Train a, Layer N K S T A B ∧ Wins N K D A B ∧ diff D S T ≤ diff D A B := by
  obtain ⟨x,hs,ht⟩ := as_coordinates S T hp.left hp.right
  have hx := (layer_iff (by omega) hp hd hk hs ht).mpr (self hp K)
  have hu : ContinuousOn (weighted signs (D 0)) (layer K S T N) := by
    apply continuousOn_finset_sum
    intro i _
    apply continuousOn_const.mul
    intro y hy
    exact (strict_zero (by omega : 2≤N+K+1) hc (y i) (hy.1.1 i)).continuousAt.comp
      (f:=fun r : Coords N => r i) (x:=y) (continuous_apply i).continuousAt |>.continuousWithinAt
  obtain ⟨y,hy,hmax⟩ := (compact ..).exists_isMaxOn ⟨x,hx⟩ hu
  let A := from_row y hy.1 true
  let B := from_row y hy.1 false
  have hv := (layer_iff (by omega) hp hd hk (A:=A) (B:=B) (r:=y) rfl rfl).mp hy
  have he : weighted signs (D 0) y=diff D A B := signed_sum y _
  refine ⟨A,B,hv,?_,(objective_read hs ht D).symm.trans_le ((hmax hx).trans_eq he)⟩
  intro R W hh
  obtain ⟨v,hr,hw⟩ := as_coordinates R W hh.pair.left hh.pair.right
  exact (objective_read hr hw D).symm.trans_le ((hmax
    ((layer_iff (by omega) hp hd hk hr hw).mpr (chain hv hh))).trans_eq he)

end Kasumi.Buried.Moment.Pencil
#print axioms Kasumi.Buried.Moment.Pencil.compact
#print axioms Kasumi.Buried.Moment.Pencil.self
#print axioms Kasumi.Buried.Moment.Pencil.chain
#print axioms Kasumi.Buried.Moment.Pencil.reverse
#print axioms Kasumi.Buried.Moment.Pencil.maximum
