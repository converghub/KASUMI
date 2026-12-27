import InteriorRankCount

/-! A symmetric loss for which every pair permits a common answer while a single triple of admissible inputs rules out every rule. This applies at each positive tolerance. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

theorem common_three (hn : 3≤n) (hd : 0<d) :
    ∃ f g w : Fin n → ℝ, Pairing f g ∧ Pairing f w ∧
    Covers d f f ∧ Covers d g f ∧ Covers d w f ∧ f≠g ∧ f≠w ∧ g≠w := by
  let A := around (second_inside hn).1
  obtain ⟨f,hf,ht⟩ := center_speed A (a:=2) (by norm_num) (by norm_num)
  obtain ⟨D,hD,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ht
  let t := min D (d/4)
  have hp : 0<t := lt_min hD (by positivity)
  have hu : t≤D := min_le_left _ _
  have hv : t≤d/4 := min_le_right _ _
  obtain ⟨g,hg,hg₁,hg₂⟩ := h (show t∈Ioc (0:ℝ) D from ⟨hp,hu⟩)
  obtain ⟨w,hw,hw₁,hw₂⟩ := h (show t/2∈Ioc (0:ℝ) D from
    ⟨half_pos hp,(half_lt_self hp).le.trans hu⟩)
  have hy : f≠g := by
    intro he
    have hh := hg₁.1
    rw [he,travel,sub_self,abs_zero] at hh
    linarith only [hh,hp]
  have hz : f≠w := by
    intro he
    have hh := hw₁.1
    rw [he,travel,sub_self,abs_zero] at hh
    linarith only [hh,hp]
  have hx : g≠w := by
    intro he
    have hh := hg₁.1
    rw [he] at hh
    linarith only [hh,hw₁.2]
  refine ⟨f,g,w,hg,hw,⟨inside_box hf,inside_box hf,fun i => by simpa using hd.le⟩,
    ⟨inside_box hg.2.1,inside_box hf,?_⟩,⟨inside_box hw.2.1,inside_box hf,?_⟩,hy,hz,hx⟩
  · intro i
    rw [abs_sub_comm]
    change travel f g i≤d
    rcases eq_or_ne i A.mid with rfl|hi
    · linarith only [hg₁.2,hv]
    linarith only [hg₂ i hi,hp,hv]
  intro i
  rw [abs_sub_comm]
  change travel f w i≤d
  rcases eq_or_ne i A.mid with rfl|hi
  · linarith only [hw₁.2,hp,hv]
  linarith only [hw₂ i hi,hp,hv]

def color (f g w : Fin n → ℝ) : Fin 3 :=
  if ordered w=f then 0 else if ordered w=g then 1 else 2

def allowed (f g w : Fin n → ℝ) (z : Fin 3) := z≠color f g w

theorem missing_color (a b : Fin 3) : ∃ z : Fin 3, z≠a ∧ z≠b := by
  fin_cases a <;> fin_cases b <;> decide

theorem pairwise_fails (hn : 3≤n) (hd : 0<d) :
    ∃ P : (Fin n → ℝ) → Fin 3 → Prop, SymmetricGoal P ∧
    (∀ f g, ∃ z, P f z ∧ P g z) ∧ ¬Raw d P ∧ ∀ S : Set (Fin n), ¬Reduced S d P := by
  obtain ⟨f,g,w,hg,hw,hf,h₁,h₂,h₃,h₄,h₅⟩ := common_three hn hd
  have hr : ¬Raw d (allowed f g) := by
    rintro ⟨F,hF⟩
    have ha := hF f f hf
    have hb := hF g f h₁
    have hc := hF w f h₂
    simp only [allowed,color,ordered_self hg.1.1.monotone,ordered_self hg.2.1.1.monotone,
      ordered_self hw.2.1.1.monotone,←hg.2.2,←hw.2.2,h₃.symm,h₄.symm,h₅.symm,
      if_true,if_false] at ha hb hc
    omega
  refine ⟨allowed f g,?_,fun u v => missing_color _ _,hr,fun _ h => hr (read_all h)⟩
  intro u v h z hz
  rw [allowed,color,←ordered_perm h]
  exact hz

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.common_three
#print axioms Kasumi.InteriorRank.missing_color
#print axioms Kasumi.InteriorRank.pairwise_fails
