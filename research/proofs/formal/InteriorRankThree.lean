import InteriorRankCount

/-! For three entries the positive-width classification is exact, including the transition where both triples have a repeated endpoint. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

variable {S : Set (Fin 3)} {q : ℝ}

def tripleA {K : Type} [_root_.Field K] (q : K) : Fin 3 → K := ![0,(1+q)/2,1-q/2]
def tripleB {K : Type} [_root_.Field K] (q : K) : Fin 3 → K := ![q/2,(1-q)/2,1]

theorem at_two (x y z : ℝ) : (![x,y,z] : Fin 3 → ℝ) 2=z := rfl

theorem matched_three (q : ℝ) : moments (tripleA q)=moments (tripleB q) := by
  funext i
  fin_cases i <;> norm_num [moments,Fin.sum_univ_three,tripleA,tripleB,at_two] <;> ring

theorem ordered_three (hq : q∈Icc (0:ℝ) (1/2)) :
    Monotone (tripleA q) ∧ Monotone (tripleB q) := by
  constructor <;> rw [Fin.monotone_iff_le_succ] <;> intro i <;> fin_cases i <;>
    norm_num [tripleA,tripleB,at_two] <;> linarith only [hq.1,hq.2]

theorem boxed_three (hq : q∈Icc (0:ℝ) (1/2)) : Boxed (tripleA q) ∧ Boxed (tripleB q) := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [tripleA,tripleB,at_two] <;>
    constructor <;> linarith only [hq.1,hq.2]

theorem three_distance (hq : 0≤q) (i : Fin 3) :
    travel (tripleA q) (tripleB q) i=if i=1 then q else q/2 := by
  have hp := div_nonneg hq (by norm_num : (0:ℝ)≤2)
  fin_cases i
  · change |0-q/2|=q/2
    rw [zero_sub,abs_neg,abs_of_nonneg hp]
  · change |(1+q)/2-(1-q)/2|=q
    rw [show (1+q)/2-(1-q)/2=q by ring,abs_of_nonneg hq]
  change |1-q/2-1|=q/2
  rw [show 1-q/2-1= -(q/2) by ring,abs_neg,abs_of_nonneg hp]

theorem three_loss (hd : 0<d) (hd' : d<1/4) (hs : Retains S d) : (1 : Fin 3)∈S := by
  by_contra hm
  let q := min (4*d) (1/2)
  have hq : q∈Icc (0:ℝ) (1/2) := ⟨by unfold q;positivity,min_le_right _ _⟩
  have hu : 2*d<q := lt_min (by linarith only [hd]) (by linarith only [hd'])
  have hl : q≤4*d := min_le_left _ _
  obtain ⟨hx,hy⟩ := ordered_three hq
  obtain ⟨hb,hc⟩ := boxed_three hq
  have he : Edge S d (tripleA q) (tripleB q) := by
    intro i hi
    rw [three_distance hq.1,if_neg (show i≠1 by rintro rfl;exact hm hi)]
    linarith only [hl]
  have hh := hs _ _ hx hy hb hc (matched_three q) he 1
  rw [three_distance hq.1,if_pos rfl] at hh
  exact (not_le.mpr hu) hh

theorem half_three {F G : Fin 3 → ℝ} (hf : Monotone F) (hg : Monotone G)
    (hx : Boxed F) (hy : Boxed G) (hm : moments F=moments G) : travel F G 1≤1/2 := by
  have h := congrFun hm 1
  simp only [moments,Fin.sum_univ_three,Fin.val_one,pow_one] at h
  have hl := hf (show (0:Fin 3)≤1 by decide)
  have hu := hf (show (1:Fin 3)≤2 by decide)
  have hl' := hg (show (0:Fin 3)≤1 by decide)
  have hu' := hg (show (1:Fin 3)≤2 by decide)
  rw [travel,abs_le]
  constructor <;> linarith only [hl,hu,hl',hu',h,(hx 0).1,(hy 0).1,(hx 2).2,(hy 2).2]

theorem three_exact (hd : 0<d) : Retains S d ↔ (1:Fin 3)∈S ∨ 1/4≤d := by
  constructor
  · intro hs
    exact or_iff_not_imp_right.mpr (fun h => three_loss hd (lt_of_not_ge h) hs)
  rintro h F G hf hg hx hy hm he
  apply all_widths (n:=3) (S:=middle 3) le_rfl hd.le Subset.rfl F G hf hg hx hy hm
  intro i hi
  have h₁ : i=1 := by
    obtain ⟨hu,hv⟩ := hi
    omega
  rw [h₁]
  rcases h with hs|ht
  · exact he _ hs
  linarith only [ht,half_three hf hg hx hy hm]

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.at_two
#print axioms Kasumi.InteriorRank.matched_three
#print axioms Kasumi.InteriorRank.ordered_three
#print axioms Kasumi.InteriorRank.boxed_three
#print axioms Kasumi.InteriorRank.three_distance
#print axioms Kasumi.InteriorRank.three_loss
#print axioms Kasumi.InteriorRank.half_three
#print axioms Kasumi.InteriorRank.three_exact
