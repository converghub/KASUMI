import InteriorRankProfile

/-! The unit endpoint coefficient cannot be lowered, even if the entire row bounds both outer displacements. Sharpness occurs at arbitrarily small scales with all sites distinct and interior. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

variable (A : Trio n)

theorem part_le {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) (i : Fin n) : part A s i≤1 := by
  unfold part
  split_ifs <;> linarith only [hs.1,hs.2]

theorem near_unit (ha : 0≤a) (ha' : a<1) (hj : j=A.lo ∨ j=A.hi) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ f g : Fin n → ℝ, Pairing f g ∧
      (∀ i, travel f g i<t) ∧ a*t<travel f g j := by
  let m₀ := (1+a)/2
  have hm : m₀∈Ioo (0:ℝ) 1 := by
    unfold m₀
    constructor <;> linarith only [ha,ha']
  have hsq : a<m₀*m₀ := by
    have h₀ := sq_pos_of_pos (sub_pos.mpr ha')
    unfold m₀
    nlinarith only [h₀]
  have hs : ∃ s∈Ioo (0:ℝ) 1, part A s j=m₀ := by
    rcases hj with rfl|rfl
    · exact ⟨m₀,hm,(part_three A m₀).1⟩
    refine ⟨1-m₀,⟨sub_pos.mpr hm.2,sub_lt_self _ hm.1⟩,?_⟩
    rw [(part_three A _).2.2,sub_sub_cancel]
  obtain ⟨s,hs,he⟩ := hs
  let L := fun i => if i=j then a else 0
  have hl (i) : 0≤L i := by unfold L; split; exacts [ha,le_rfl]
  have hlo (i) : L i=0 ∨ L i<m₀*part A s i := by
    unfold L
    split_ifs with hi
    · rw [hi,he]
      exact .inr hsq
    exact .inl rfl
  have hu (i) : m₀*part A s i<1 :=
    (mul_le_of_le_one_right hm.1.le (part_le A hs i)).trans_lt hm.2
  obtain ⟨f,_,hf⟩ := realize A hs hm.1 hl hlo (H:=fun _ => 1) hu
  filter_upwards [hf] with t ht
  obtain ⟨g,hg,h⟩ := ht
  exact ⟨f,g,hg,fun i => by simpa only [mul_one] using (h i).2,
    by simpa only [L,if_pos rfl,mul_comm a t] using (h j).1⟩

def edgePattern (i : Fin n) (a : ℝ) :=
  ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ f g : Fin n → ℝ, Pairing f g ∧
    (∀ j, travel f g j<t) ∧ a*t<travel f g i

theorem sharp_scale (hn : 3≤n) (ha : 0≤a) (ha' : a<1) :
    edgePattern (first hn) a ∧ edgePattern (first hn).rev a := by
  let F := around (second_inside hn).1
  let G := around (second_inside hn).2
  have hl : first hn=F.lo := Fin.ext (by simp [F,around,second,first])
  have hr : (first hn).rev=G.hi := Fin.ext (by
    simp only [G,around,second,first,Fin.val_rev]
    omega)
  exact ⟨near_unit F ha ha' (.inl hl),near_unit G ha ha' (.inr hr)⟩

theorem sharp_ratio (hi : edgePattern i a) (ha : 0≤a) (hr : 0<r) :
    ∃ f g : Fin n → ℝ, Pairing f g ∧
      (∀ j, travel f g j<r) ∧ ∀ j, a*travel f g j<travel f g i := by
  obtain ⟨t,⟨f,g,hfg,hu,hl⟩,ht⟩ := (hi.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, t<r from
    compare_small continuous_id continuous_const hr)).exists
  exact ⟨f,g,hfg,fun j => (hu j).trans ht,
    fun j => (mul_le_mul_of_nonneg_left (hu j).le ha).trans_lt hl⟩

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.part_le
#print axioms Kasumi.InteriorRank.near_unit
#print axioms Kasumi.InteriorRank.sharp_scale
#print axioms Kasumi.InteriorRank.sharp_ratio
