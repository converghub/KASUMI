import InteriorRankTrio

/-! The factors contributed by sites outside the three-site group stay positive at coalescence. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

def distance (f : Fin n → ℝ) (i : Fin n) (J : Finset (Fin n)) := ∏ j∈J, |f i-f j|

theorem split_distance {a b c : Fin n} (f : Fin n → ℝ) (h₁ : a≠b) (h₂ : a≠c) (h₃ : b≠c) :
    size f a=|f a-f b| * |f a-f c| * distance f a (((Finset.univ.erase a).erase b).erase c) := by
  rw [size,sideProduct,Finset.abs_prod,←Finset.mul_prod_erase _ _
    (show b∈Finset.univ.erase a by simp [h₁.symm]),←Finset.mul_prod_erase _ _
    (show c∈(Finset.univ.erase a).erase b by simp [h₂.symm,h₃.symm]),mul_assoc,distance]

variable (A : Trio n) (s : ℝ)

def remotes (A : Trio n) := ((Finset.univ.erase A.lo).erase A.mid).erase A.hi

theorem remote (i : Fin n) : i∈remotes A ↔ ¬group A i := by
  simp only [remotes,group,Finset.mem_erase,Finset.mem_univ,and_true,not_or]
  tauto

theorem distance_cont (i : Fin n) (J : Finset (Fin n)) :
    Continuous fun h => distance (packed A s h) i J := by
  apply continuous_finset_prod
  intro j _
  exact ((pack_cont _ _ _).sub (pack_cont _ _ _)).abs

theorem speed_cont (i : Fin n) : Continuous fun h => size (packed A s h) i := by
  simp only [size,sideProduct,Finset.abs_prod]
  exact distance_cont A s i (Finset.univ.erase i)

theorem outside_base (hi : ¬ group A i) : baseIndex A i=i :=
  if_neg (by unfold group at hi;tauto)

theorem separated_base (hi : ¬ group A i) (hj : j≠i) :
    packed A s 0 i≠packed A s 0 j := by
  rw [packed_zero,packed_zero]
  rcases lt_or_gt_of_ne hj with h|h
  · exact (grid_strict (separate A h (fun ht => hi ht.2))).ne'
  exact (grid_strict (separate A h (fun ht => hi ht.1))).ne

theorem outside_positive (hi : ¬ group A i) : 0<size (packed A s 0) i := by
  rw [size,sideProduct,Finset.abs_prod]
  exact Finset.prod_pos fun _ hj =>
    abs_pos.mpr (sub_ne_zero.mpr (separated_base A s hi (Finset.mem_erase.mp hj).1))

def baseMass (A : Trio n) := ∏ j∈remotes A, |grid A.mid-grid j|

theorem base_positive : 0<baseMass A := by
  apply Finset.prod_pos
  intro j hj
  have hh := (remote A j).mp hj
  exact abs_pos.mpr (sub_ne_zero.mpr (grid_strict.injective.ne
    (show A.mid≠j by unfold group at hh;exact fun h => hh (.inr (.inl h.symm)))))

theorem base_value (hi : group A i) : distance (packed A s 0) i (remotes A)=baseMass A := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [packed_zero,packed_zero,merged A hi,outside_base A ((remote A j).mp hj)]

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.split_distance
#print axioms Kasumi.InteriorRank.remote
#print axioms Kasumi.InteriorRank.distance_cont
#print axioms Kasumi.InteriorRank.speed_cont
#print axioms Kasumi.InteriorRank.outside_base
#print axioms Kasumi.InteriorRank.separated_base
#print axioms Kasumi.InteriorRank.outside_positive
#print axioms Kasumi.InteriorRank.base_positive
#print axioms Kasumi.InteriorRank.base_value
