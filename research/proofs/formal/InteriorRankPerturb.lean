import InteriorRankSlope
import InteriorRankInterior

/-! A simultaneous local construction with exact lower moments. Every sufficiently small positive scale is permitted. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

def OpenRow (f : Fin n → ℝ) := StrictMono f ∧ ∀ i, f i∈Ioo (0:ℝ) 1

def Pairing (f g : Fin n → ℝ) := OpenRow f ∧ OpenRow g ∧ moments f=moments g

theorem inside_box (h : OpenRow f) : Boxed f :=
  fun i => ⟨(h.2 i).1.le,(h.2 i).2.le⟩

theorem recover_level (hn : 0<n) (hg : StrictMono g)
    (h : ∀ i, (monicRow f).eval (g i)=a) : monicRow f-monicRow g=C a := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hg.injective.injOn
  · rw [Finset.card_univ,Fintype.card_fin,Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_sub,coeff_sub,coeff_C,if_neg (show k≠0 by omega),
      monicRow,monicRow,match_top (note_count f) (note_count g) hk,sub_self,sub_self]
  intro i _
  rw [eval_sub,eval_sub,h,monic_at,eval_C,sub_zero,sub_self]

theorem compare_small {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : a 0<b 0) : ∀ᶠ t : ℝ in 𝓝[>] 0, a t<b t :=
  ((ha.tendsto 0).eventually_lt (hb.tendsto 0) h).filter_mono nhdsWithin_le_nhds

theorem spread_control (hf : OpenRow f) (w : Fin n → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ g, (∀ i : Fin n, |f i-g i|<t*w i) → OpenRow g := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0<f i-t*w i ∧ f i+t*w i<1 := by
    apply eventually_all.mpr
    intro i
    refine (compare_small (a:=fun _ => 0) (b:=fun t => f i-t*w i) continuous_const
      (continuous_const.sub (continuous_id.mul continuous_const)) ?_).and
        (compare_small (a:=fun t => f i+t*w i) (b:=fun _ => 1)
          (continuous_const.add (continuous_id.mul continuous_const)) continuous_const ?_)
    · simpa using (hf.2 i).1
    simpa using (hf.2 i).2
  have hq : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, i<j → f i+t*w i<f j-t*w j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i<j
    · apply Eventually.mono (compare_small (a:=fun t => f i+t*w i)
        (b:=fun t => f j-t*w j) (continuous_const.add (continuous_id.mul continuous_const))
        (continuous_const.sub (continuous_id.mul continuous_const)) (by simpa using hf.1 hij))
      exact fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [hp,hq] with t h₁ h₂
  intro g hg
  constructor
  · intro i j hij
    linarith only [(abs_lt.mp (hg i)).1,(abs_lt.mp (hg j)).2,h₂ i j hij]
  intro i
  constructor <;> linarith only [(abs_lt.mp (hg i)).1,(abs_lt.mp (hg i)).2,(h₁ i).1,(h₁ i).2]

theorem local_pair (hn : 0<n) (hf : OpenRow f) {L H : Fin n → ℝ}
    (hl : ∀ i, 0≤L i) (hb : ∀ i, L i*size f i<x ∧ x<H i*size f i) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ g, Pairing f g ∧ ∀ i, travel f g i∈Ioo (h*L i) (h*H i) := by
  have hu := eventually_all.mpr (fun i => locate_shift hf.1 i (hl i) (hb i).1 (hb i).2)
  filter_upwards [hu,spread_control hf H] with h hh hp
  choose g hg using hh
  have hs := hp g (fun i => (hg i).2.2)
  exact ⟨g,⟨hf,hs,level_moments (recover_level hn hs.1 (fun i => (hg i).1))⟩,fun i => (hg i).2⟩

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.inside_box
#print axioms Kasumi.InteriorRank.recover_level
#print axioms Kasumi.InteriorRank.compare_small
#print axioms Kasumi.InteriorRank.spread_control
#print axioms Kasumi.InteriorRank.local_pair
