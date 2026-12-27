import InteriorRankBands

/-! Rankwise outcomes from exact rational boxes. Unresolved comparisons remain unresolved. Every marked separation is strict, even when an open box has a boundary at twice the allowance. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

variable {B : Bands n} {q : ℚ}

def lowDistance (B : Bands n) (i : Fin n) := max (B.lo i-B.f i) (B.f i-B.hi i)
def highDistance (B : Bands n) (i : Fin n) := max (B.f i-B.lo i) (B.hi i-B.f i)

def mark (B : Bands n) (q : ℚ) (i : Fin n) : Ordering :=
  if highDistance B i≤2*q then .lt else if 2*q≤lowDistance B i then .gt else .eq

def upperSet (B : Bands n) (q : ℚ) := {i | mark B q i=.lt}

theorem inside_distance (h : Fits B g) (i : Fin n) :
    travel (castRow B.f) g i∈Ioo (lowDistance B i:ℝ) (highDistance B i:ℝ) := by
  have ⟨hl,hu⟩ := h.2.2.2.2.2 i
  simp only [travel,castRow,Set.mem_Ioo,lowDistance,highDistance,Rat.cast_max,Rat.cast_sub]
  let m := (B.f i:ℝ)-g i
  have hh := le_abs_self m
  have hh' := neg_le_abs m
  dsimp only [m] at hh hh'
  constructor
  · rw [max_lt_iff]
    constructor <;> linarith only [hl,hu,hh,hh']
  rw [abs_lt]
  constructor
  · linarith only [hu,le_max_right ((B.f i:ℝ)-B.lo i) ((B.hi i:ℝ)-B.f i)]
  linarith only [hl,le_max_left ((B.f i:ℝ)-B.lo i) ((B.hi i:ℝ)-B.f i)]

theorem marked_near (h : Fits B g) (hi : mark B q i=.lt) : travel (castRow B.f) g i<2*(q:ℝ) := by
  have ht : highDistance B i≤2*q := by
    unfold mark at hi
    split_ifs at hi
    assumption
  exact (inside_distance h i).2.trans_le (by exact_mod_cast ht)

theorem marked_far (h : Fits B g) (hi : mark B q i=.gt) : 2*(q:ℝ)<travel (castRow B.f) g i := by
  have ht : 2*q≤lowDistance B i := by
    unfold mark at hi
    split_ifs at hi
    assumption
  exact lt_of_le_of_lt (by exact_mod_cast ht) (inside_distance h i).1

theorem marked_edge (h : Fits B g) {S : Set (Fin n)} (hs : S⊆upperSet B q) :
    Ambiguous S (q:ℝ) (castRow B.f) g :=
  pair_iff.mpr ⟨h.1,h.2.2.1.monotone,h.2.1,h.2.2.2.1,fits_moments h,
    fun _ hi => (marked_near h (hs hi)).le⟩

theorem missing_test (hn : 0<n) (hb : accepted B=true) (hi : mark B q i=.gt)
    {S : Set (Fin n)} (hs : S⊆upperSet B q) : ¬Retains S (q:ℝ) := by
  obtain ⟨g,hg⟩ := accepted_pair hn hb
  obtain ⟨hf,hn,hx,hy,hm,he⟩ := pair_iff.mp (marked_edge hg hs)
  intro ht
  exact (not_le.mpr (marked_far hg hi)) (ht _ _ hf hn hx hy hm he i)

theorem ratio_test (h : Fits B g) (hq : 0≤q) (hr : q*highDistance B i≤lowDistance B j) :
    (q:ℝ)*travel (castRow B.f) g i<travel (castRow B.f) g j := by
  have hu := mul_le_mul_of_nonneg_left (inside_distance h i).2.le
    ((Rat.cast_nonneg (K:=ℝ)).mpr hq)
  exact (hu.trans (by exact_mod_cast hr : (q:ℝ)*(highDistance B i:ℝ)≤(lowDistance B j:ℝ))).trans_lt
    (inside_distance h j).1

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.inside_distance
#print axioms Kasumi.InteriorRank.marked_near
#print axioms Kasumi.InteriorRank.marked_far
#print axioms Kasumi.InteriorRank.marked_edge
#print axioms Kasumi.InteriorRank.missing_test
#print axioms Kasumi.InteriorRank.ratio_test
