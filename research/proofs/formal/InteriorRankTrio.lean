import InteriorRankPerturb

/-! Three neighboring sites that merge while all other sites remain separated. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

structure Trio (n : ℕ) where
  lo : Fin n
  mid : Fin n
  hi : Fin n
  step : lo.val+1=mid.val
  next : mid.val+1=hi.val

def around (hi : i∈middle n) : Trio n :=
  ⟨⟨i.val-1,by omega⟩,i,⟨i.val+1,hi.2⟩,by simp only [Nat.sub_add_cancel hi.1],rfl⟩

variable (A : Trio n)

theorem ordered_indices : A.lo<A.mid ∧ A.mid<A.hi := by
  have h := A.step
  have h' := A.next
  omega

def group (A : Trio n) (j : Fin n) := j=A.lo ∨ j=A.mid ∨ j=A.hi

def baseIndex (A : Trio n) (i : Fin n) := if i=A.lo ∨ i=A.hi then A.mid else i

theorem merged (hi : group A i) : baseIndex A i=A.mid := by
  unfold baseIndex
  split
  · rfl
  rcases hi with h|h|h <;> tauto

theorem separate (hij : i<j) (h : ¬(group A i ∧ group A j)) :
    baseIndex A i<baseIndex A j := by
  have h₁ := A.step
  have h₂ := A.next
  unfold group at h
  unfold baseIndex
  split_ifs <;> omega

def grid (i : Fin n) : ℝ := ((i.val:ℝ)+1)/(n+1)

theorem regular_grid (i : Fin n) : grid i∈Ioo (0:ℝ) 1 := by
  refine ⟨by unfold grid;positivity,(div_lt_one (by positivity : 0<(n:ℝ)+1)).mpr ?_⟩
  exact add_lt_add_of_lt_of_le (Nat.cast_lt.mpr i.isLt) le_rfl

theorem grid_strict : StrictMono (grid (n:=n)) := by
  intro i j hij
  exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le (Nat.cast_lt.mpr hij) le_rfl) (by positivity)

def offset (s : ℝ) (i : Fin n) : ℝ := if i=A.lo then s-1 else if i=A.hi then s else 0

def packed (s h : ℝ) (i : Fin n) := grid (baseIndex A i)+h*offset A s i

theorem three_values (s h : ℝ) :
    packed A s h A.lo=grid A.mid+h*(s-1) ∧ packed A s h A.mid=grid A.mid ∧
    packed A s h A.hi=grid A.mid+h*s := by
  have ⟨hl,hr⟩ := ordered_indices A
  simp [packed,offset,baseIndex,hl.ne',hr.ne,(hl.trans hr).ne']

theorem packed_zero (s : ℝ) (i : Fin n) : packed A s 0 i=grid (baseIndex A i) := by
  rw [packed,zero_mul,add_zero]

theorem pack_cont (s : ℝ) (i : Fin n) : Continuous fun h => packed A s h i :=
  continuous_const.add (continuous_id.mul continuous_const)

theorem group_order {s h : ℝ} (hs : s∈Ioo (0:ℝ) 1) (hh : 0<h) (hij : i<j)
    (hi : group A i) (hj : group A j) : packed A s h i<packed A s h j := by
  have ⟨hl,hr⟩ := ordered_indices A
  have ht := three_values A s h
  have hu := mul_neg_of_pos_of_neg hh (sub_neg.mpr hs.2)
  have hv := mul_pos hh hs.1
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> first
  | omega
  | linarith only [hu,hv,ht.1,ht.2.1,ht.2.2]

theorem pack_open {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) : ∀ᶠ h : ℝ in 𝓝[>] 0, OpenRow (packed A s h) := by
  have hl : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, packed A s h i∈Ioo (0:ℝ) 1 := by
    apply eventually_all.mpr
    intro i
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (pack_cont A s i).continuousAt.eventually (isOpen_Ioo.eventually_mem
      (by simp only [packed_zero];exact regular_grid _))
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i j, i<j → packed A s h i<packed A s h j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i<j
    · by_cases hg : group A i ∧ group A j
      · exact eventually_mem_nhdsWithin.mono fun h hh _ => group_order A hs hh hij hg.1 hg.2
      have he := compare_small (pack_cont A s i) (pack_cont A s j)
        (by simp only [packed_zero];exact grid_strict (separate A hij hg))
      exact he.mono fun _ hh _ => hh
    exact Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [hl,hp] with h hb hm
  exact ⟨fun _ _ hij => hm _ _ hij,hb⟩

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.ordered_indices
#print axioms Kasumi.InteriorRank.merged
#print axioms Kasumi.InteriorRank.separate
#print axioms Kasumi.InteriorRank.regular_grid
#print axioms Kasumi.InteriorRank.grid_strict
#print axioms Kasumi.InteriorRank.three_values
#print axioms Kasumi.InteriorRank.packed_zero
#print axioms Kasumi.InteriorRank.pack_cont
#print axioms Kasumi.InteriorRank.group_order
#print axioms Kasumi.InteriorRank.pack_open
