import ThermalData

/-! A complete graph with two prescribed families of decay rates.
The two signs on each four-vertex block are independent. A common
positive background couples even distinct blocks to the same tracer. -/
noncomputable section
namespace Kasumi.Thermal
open Finset PhaseDrag

abbrev Node (J : Type*) := Option (J × Bool × Bool)

variable {J : Type*}

def wave (side : Bool) (w : J → ℝ) : Node J → ℝ
  | none => 0
  | some (j,a,b) => (if (if side then b else a) then 1 else -1) * w j

theorem wave_deriv {w : ℝ → J → ℝ} {v : J → ℝ} {t : ℝ}
    (h : ∀ j, HasDerivAt (fun u => w u j) (v j) t) (side : Bool) (i : Node J) :
    HasDerivAt (fun u => wave side (w u) i) (wave side v i) t := by
  rcases i with _ | ⟨j,a,b⟩
  · exact hasDerivAt_const _ _
  exact (h j).const_mul ((if (if side then b else a) then 1 else -1) : ℝ)

theorem wave_sum [Fintype J] (s : Bool) (w : J → ℝ) : ∑ i, wave s w i = 0 := by
  rw [Fintype.sum_option, wave, zero_add, Fintype.sum_prod_type]
  refine sum_eq_zero fun j _ => ?_
  cases s <;> simp [Fintype.sum_prod_type,Fintype.sum_bool,wave]
  ring

theorem wave_sq [Fintype J] (s : Bool) (w : J → ℝ) :
    (∑ i, (wave s w i)^2) = 4*(∑ j, w j ^ 2) := by
  rw [Fintype.sum_option, wave, zero_pow (by decide : 2 ≠ 0), zero_add,
    Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  cases s <;> simp [Fintype.sum_prod_type,Fintype.sum_bool,wave]

def toggle (s : Bool) : Node J → Node J
  | none => none
  | some (j,a,b) => if s then some (j,a,!b) else some (j,!a,b)

def nodeWeight (c : J → ℝ) : Node J → ℝ
  | none => 0
  | some (j,_,_) => c j

open scoped Classical in
def bond (s : Bool) (c : J → ℝ) (i j : Node J) : ℝ :=
  if toggle s i = j then nodeWeight c i else 0

theorem bond_symm (s : Bool) (c : J → ℝ) : Symm (bond s c) := by
  have hi : Function.Involutive (toggle s : Node J → Node J) := by
    rintro (_ | ⟨j,a,b⟩)
    · rfl
    cases s <;> simp [toggle]
  intro i j
  by_cases h : toggle s i = j
  · subst j
    rw [bond,bond,hi,if_pos rfl,if_pos rfl]
    rcases i with _ | ⟨j,a,b⟩
    · rfl
    cases s <;> rfl
  have h' : toggle s j ≠ i := by
    rintro rfl
    exact h (hi j)
  simp [bond,h,h']

theorem bond_nonneg (s : Bool) {c : J → ℝ} (hc : ∀ j, 0 ≤ c j)
    (i j : Node J) : 0 ≤ bond s c i j := by
  unfold bond
  split
  · rcases i with _ | ⟨d,a,b⟩
    · exact le_rfl
    exact hc d
  exact le_rfl

theorem bond_lap [Fintype J] (s : Bool) (c : J → ℝ) (x : Node J → ℝ) (i : Node J) :
    lap (bond s c) x i = nodeWeight c i * (x i-x (toggle s i)) := by
  simp [lap,bond,ite_mul]

theorem graph [Fintype J] (l r : J → ℝ) (hl : ∀ i, 0 < l i) (hr : ∀ i, 0 < r i) :
    ∃ k : Node J → Node J → ℝ, Law k ∧ (∀ i j, 0 < k i j) ∧
      ∀ (side : Bool) (w : J → ℝ),
        lap k (wave side w) = wave side (fun j => (if side then r j else l j)*w j) := by
  let low : Option J → ℝ := fun i => i.elim 1 (fun j => min (l j) (r j))
  obtain ⟨a,_,hmin⟩ := exists_min_image univ low univ_nonempty
  have ha : 0 < low a := by
    cases a with
    | none => exact one_pos
    | some j => exact lt_min (hl j) (hr j)
  let m := (Fintype.card (Node J) : ℝ)
  have hm : 0 < m := by dsimp only [m]; exact_mod_cast (Fintype.card_pos (α:=Node J))
  let base := low a / m
  let u := fun j => (l j - low a)/2
  let v := fun j => (r j - low a)/2
  have hu (j : J) : 0 ≤ u j :=
    div_nonneg (sub_nonneg.mpr ((hmin (some j) (mem_univ _)).trans (min_le_left _ _))) (by norm_num)
  have hv (j : J) : 0 ≤ v j :=
    div_nonneg (sub_nonneg.mpr ((hmin (some j) (mem_univ _)).trans (min_le_right _ _))) (by norm_num)
  let k := fun i j => base + bond false u i j + bond true v i j
  have pos (i j : Node J) : 0 < k i j :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (div_pos ha hm) (bond_nonneg false hu i j))
      (bond_nonneg true hv i j)
  refine ⟨k,⟨?_,fun i j => (pos i j).le⟩,pos,?_⟩
  · intro i j
    dsimp only [k]
    rw [bond_symm false u i j,bond_symm true v i j]
  intro s w
  funext i
  have hb : (∑ j, base * (wave s w i - wave s w j)) = low a * wave s w i := by
    rw [←mul_sum,sum_sub_distrib,wave_sum,sub_zero,sum_const,card_univ,nsmul_eq_mul,
      ←mul_assoc,div_mul_cancel₀ _ hm.ne']
  rw [lap]
  simp only [k,add_mul,sum_add_distrib,hb]
  change low a * wave s w i + lap (bond false u) (wave s w) i +
    lap (bond true v) (wave s w) i = _
  rw [bond_lap,bond_lap]
  rcases i with _ | ⟨j,b,c⟩
  · simp [wave,nodeWeight]
  cases s <;> cases b <;> cases c <;> simp [wave,nodeWeight,toggle,u,v] <;> ring

end Kasumi.Thermal
#print axioms Kasumi.Thermal.wave_deriv
#print axioms Kasumi.Thermal.wave_sum
#print axioms Kasumi.Thermal.wave_sq
#print axioms Kasumi.Thermal.bond_symm
#print axioms Kasumi.Thermal.bond_nonneg
#print axioms Kasumi.Thermal.bond_lap
#print axioms Kasumi.Thermal.graph
