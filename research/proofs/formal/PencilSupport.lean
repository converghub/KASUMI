import PencilLayer

/-! N chambers with K known moments have at most N+K distinct interior pressures at an optimum for the specified Nth difference. -/
noncomputable section
namespace Kasumi.Buried.Moment.Pencil
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {r : Coords N}

theorem at_optimum (hn : 0<N) (hp : Pair N S T) (hd : offset S T≠0) (hk : K≤N)
    (us : row r true=S.points) (ut : row r false=T.points)
    (hw : Wins N K D S T) : Station a r (N+K) D := by
  have hr := (layer_iff hn hp hd hk us ut).mpr
    ⟨hp,rfl,fun _ _ => rfl⟩
  apply Or.inr
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [nearby a r hr.1.1] with v hv he
  simp only [Set.mem_setOf_eq,Function.comp_apply,Stationary.fix] at he ⊢
  let y := keep a r v
  have hc (i : Fin (N+K)) : constraint signs i y=lastGap (i.val+1) S T :=
    (he i).trans (hr.2 i)
  have hf : y∈feasible a signs (N-1) :=
    ⟨hv,fun i => (he ⟨i.val,by omega⟩).trans (hr.1.2 i)⟩
  have hg := (layer_iff hn hp hd hk (A:=from_row y hf true) (B:=from_row y hf false)
    (r:=y) rfl rfl).mp ⟨hf,hc⟩
  rw [signed_sum,signed_sum,us,ut]
  exact hw _ _ hg

theorem size_bound (hn : 2≤N) (hp : Pair N S T) (hd : offset S T≠0) (hk : K≤N)
    (hc : Chain a (N+K+1) D) (hm : StrictAntiOn (D (N+K)) (Ioo a.lo a.hi))
    (hw : Wins N K D S T) : small (N+K) S T := by
  classical
  obtain ⟨x,hs,ht⟩ := as_coordinates S T hp.left hp.right
  have h := at_optimum (by omega) hp hd hk hs ht hw
  have hx := ((feasible_iff x _ _ hs ht).mpr hp.matches').1
  have hu := strict_sum a signs x (D 0) (fun p => -D 1 p)
    (fun j => strict_zero (by omega : 2≤N+K+1) hc _ (hx j))
  obtain ⟨c,v,hcv,he⟩ := h.exists_multipliers_of_hasStrictFDerivAt (constraint_strict a signs x) hu
  let R := Finset.univ.filter (fun i => x i ∈ Ioo a.lo a.hi)
  refine ⟨R.image x,count_eq hc (anti_cap hm) (by omega) (by omega) c v hcv _ ?_,?_⟩
  · intro p hp'
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp'
    exact ⟨(Finset.mem_filter.mp hi).2,component_eq x he i (Finset.mem_filter.mp hi).2⟩
  intro p hp' hh
  rw [←hs,←ht,joint_mem] at hp'
  obtain ⟨i,rfl⟩ := hp'
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hh⟩,rfl⟩

end Kasumi.Buried.Moment.Pencil
#print axioms Kasumi.Buried.Moment.Pencil.at_optimum
#print axioms Kasumi.Buried.Moment.Pencil.size_bound
