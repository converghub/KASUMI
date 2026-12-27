import StationaryDomain

/-! A coordinate for every member of each equal-size train. Endpoints and coincident values are allowed. -/
noncomputable section
namespace Kasumi.Buried.Stationary

open Set
variable {a : Range} {N K : ℕ}

abbrev Coords (N : ℕ) := Bool × Fin N → ℝ

def signs (j : Bool × Fin N) : ℝ := if j.1 then 1 else -1
def row (x : Coords N) (b : Bool) := List.ofFn (fun i => x (b,i))

theorem all_signs (j : Bool × Fin N) : signs j ≠ 0 := by
  unfold signs
  split <;> norm_num

theorem signed_sum (x : Coords N) (f : ℝ → ℝ) :
    weighted signs f x = testSum (row x true) f - testSum (row x false) f := by
  rw [weighted,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [signs,row,testSum,List.map_ofFn,List.sum_ofFn,sub_eq_add_neg]

theorem count_row (x : Coords N) (b : Bool) : (row x b).length = N :=
  List.length_ofFn

theorem joint_mem (x : Coords N) (p : ℝ) :
    p ∈ row x true ++ row x false ↔ ∃ j, x j = p := by
  rw [List.mem_append,row,row,List.mem_ofFn,List.mem_ofFn]
  constructor
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨(true,i),rfl⟩
    exact ⟨(false,i),rfl⟩
  rintro ⟨⟨b,i⟩,rfl⟩
  cases b
  · exact Or.inr ⟨i,rfl⟩
  exact Or.inl ⟨i,rfl⟩

theorem as_coordinates (S T : Train a) (hS : S.points.length=N) (hT : T.points.length=N) :
    ∃ x : Coords N, row x true = S.points ∧ row x false = T.points := by
  refine ⟨fun j => if j.1 then S.points.get (Fin.cast hS.symm j.2) else
    T.points.get (Fin.cast hT.symm j.2),?_,?_⟩
  · simp only [row,if_true]
    exact ((List.ofFn_congr hS S.points.get).symm).trans (List.ofFn_get _)
  simp only [row,Bool.false_eq_true,if_false]
  exact ((List.ofFn_congr hT T.points.get).symm).trans (List.ofFn_get _)

theorem feasible_iff (x : Coords N) (S T : Train a) (hs : row x true = S.points)
    (ht : row x false = T.points) :
    x ∈ feasible a signs K ↔ Matches K S T := by
  constructor
  · intro hx j hj
    cases j with
    | zero =>
      rw [zero_power,zero_power,←hs,←ht,count_row,count_row]
    | succ j =>
      have hu := hx.2 ⟨j,hj⟩
      rw [constraint,signed_sum,hs,ht,sub_eq_zero] at hu
      exact hu
  intro hm
  constructor
  · intro i
    have hi : x i ∈ row x true ++ row x false := (joint_mem x (x i)).2 ⟨i,rfl⟩
    rw [hs,ht,List.mem_append] at hi
    exact hi.elim (S.valid _) (T.valid _)
  intro k
  rw [constraint,signed_sum,hs,ht,sub_eq_zero]
  exact hm (k.val+1) k.isLt

def from_row (x : Coords N) (hx : x ∈ feasible a signs K) (b : Bool) : Train a where
  points := row x b
  valid := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact hx.1 (b,i)

theorem nonempty_pairs (a : Range) (N K : ℕ) :
    (feasible a (signs (N:=N)) K).Nonempty := by
  refine ⟨fun _ => a.lo,fun _ => ⟨le_rfl,a.valid⟩,?_⟩
  intro k
  rw [constraint,signed_sum]
  exact sub_self _

end Kasumi.Buried.Stationary
#print axioms Kasumi.Buried.Stationary.all_signs
#print axioms Kasumi.Buried.Stationary.signed_sum
#print axioms Kasumi.Buried.Stationary.count_row
#print axioms Kasumi.Buried.Stationary.joint_mem
#print axioms Kasumi.Buried.Stationary.as_coordinates
#print axioms Kasumi.Buried.Stationary.feasible_iff
#print axioms Kasumi.Buried.Stationary.nonempty_pairs
