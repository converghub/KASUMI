import InteriorRankSharp

/-! Any one omitted interior rank can be made decisive at each sufficiently small positive width, even when every other rank is retained. The first row can be chosen independently of the width. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

variable (A : Trio n)

theorem side_half (hj : j≠A.mid) : part A (1/2) j≤1/2 := by
  unfold part
  simp only [if_neg hj];split_ifs <;> norm_num

theorem center_speed (h₁ : 0≤a) (h₂ : a<4) :
    ∃ f : Fin n → ℝ, OpenRow f ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∃ g, Pairing f g ∧ travel f g A.mid∈Ioo (a*d) (4*d) ∧
      ∀ j, j≠A.mid → travel f g j<2*d := by
  let m₀ := (a+4)/2
  have ha : a<m₀ := by unfold m₀;linarith only [h₂]
  have hm : 0<m₀ := h₁.trans_lt ha
  have hb : m₀<4 := by unfold m₀;linarith only [h₂]
  let L := fun i => if i=A.mid then a else 0
  let H := fun i => if i=A.mid then (4:ℝ) else 2
  have hl (i) : 0≤L i := by unfold L;split;exacts [h₁,le_rfl]
  have hlo (i) : L i=0 ∨ L i<m₀*part A (1/2) i := by
    unfold L
    split_ifs with h
    · rw [h,(part_three A _).2.1,mul_one]
      exact .inr ha
    exact .inl rfl
  have hu (i) : m₀*part A (1/2) i<H i := by
    unfold H
    split_ifs with h
    · rw [h,(part_three A _).2.1,mul_one]
      exact hb
    linarith only [mul_le_mul_of_nonneg_left (side_half A h) hm.le,hb]
  obtain ⟨f,hf,hh⟩ := realize A (by norm_num) hm hl hlo hu
  refine ⟨f,hf,?_⟩
  filter_upwards [hh] with d hd
  obtain ⟨g,hg,h⟩ := hd
  refine ⟨g,hg,?_,fun j hj => ?_⟩
  · simpa only [L,H,if_pos rfl,mul_comm a d,mul_comm 4 d] using h A.mid
  simpa only [H,if_neg hj,mul_comm 2 d] using (h j).2

def Alone (f : Fin n → ℝ) (i : Fin n) (d : ℝ) :=
  ∃ g, Pairing f g ∧ 2*d<travel f g i ∧ ∀ j, j≠i → travel f g j<2*d

theorem isolated_rank (hi : i∈middle n) :
    ∃ f, OpenRow f ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, Alone f i d := by
  obtain ⟨f,hf,ht⟩ := center_speed (around hi) (a:=2) (by norm_num) (by norm_num)
  refine ⟨f,hf,?_⟩
  filter_upwards [ht] with d hd
  obtain ⟨g,hg,h₀,h₁⟩ := hd
  exact ⟨g,hg,h₀.1,h₁⟩

theorem rank_forced {S : Set (Fin n)} (ha : Alone f i d) (hs : Retains S d) : i∈S := by
  by_contra hi
  obtain ⟨g,hg,hu,hl⟩ := ha
  exact not_le.mpr hu (hs f g hg.1.1.monotone hg.2.1.1.monotone (inside_box hg.1)
    (inside_box hg.2.1) hg.2.2 (fun j hj => (hl j (by rintro rfl;exact hi hj)).le) i)

theorem small_forces (i : Fin n) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ S : Set (Fin n), Retains S d → i∈middle n → i∈S := by
  by_cases hi : i∈middle n
  · obtain ⟨f,_,hh⟩ := isolated_rank hi
    exact hh.mono fun _ ht _ hs _ => rank_forced ht hs
  exact Eventually.of_forall fun _ _ _ h => (hi h).elim

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.side_half
#print axioms Kasumi.InteriorRank.center_speed
#print axioms Kasumi.InteriorRank.isolated_rank
#print axioms Kasumi.InteriorRank.rank_forced
#print axioms Kasumi.InteriorRank.small_forces
