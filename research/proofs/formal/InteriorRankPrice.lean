import InteriorRankMarks

/-! Every accepted rational record carries an exact shock half-gap. For any ranks certified close this is a lower bound on their six-output risk. Certification of all interior ranks also rules out raw designs below that price. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

open Buried.Moment.Higher Buried.Moment.Higher.Optic BuriedFV
variable {A : Buried.Range} {J : List ℝ} {T : Train A}
variable (D : ℝ) (b₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {S : Set (Fin (n+1))} {F G : Fin (n+1) → ℝ}

variable {B : Bands (n+1)} {q l u τ : ℚ}

def price (B : Bands m) (l u τ : ℚ) := lowerPrice l u τ B.level B.f

theorem price_cast (B : Bands m) (l u τ : ℚ) :
    (price B l u τ:ℝ)=lowerPrice (l:ℝ) u τ B.level (castRow B.f) := by
  simp only [price,lowerPrice,translateGap,reciprocal,node,ratio,castRow,
    Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_neg,Rat.cast_add,Rat.cast_abs,Rat.cast_sum,
    Rat.cast_prod,Rat.cast_one,Rat.cast_ofNat]

theorem rational_pair (ha : A.lo<A.hi) (hn : 1≤n) (hs : Schedule A J)
    (hl : A.lo=l) (hu : A.hi=u) (ht : J.sum=τ) (hg : Fits B G) :
    halfGap (heat A J.sum) (castRow B.f,G)=(price B l u τ:ℝ) := by
  rw [exact_price ha (by omega) (allowed_time hs).1 hg.2.1 hg.2.2.2.1 hg.2.2.2.2.1,
    price_cast,hl,hu,ht]

theorem ranked_price (ha : A.lo<A.hi) (hn : 1≤n) (hs : Schedule A J)
    (hl : A.lo=l) (hu : A.hi=u) (ht : J.sum=τ) (hb : accepted B=true)
    (hx : S⊆upperSet B q) (h : WithRanks D b₀ y₀ α L hL A J S q r) : (price B l u τ:ℝ)≤r := by
  obtain ⟨G,hg⟩ := accepted_pair (by omega) hb
  rw [←rational_pair ha hn hs hl hu ht hg]
  exact ranked_lower D b₀ y₀ α L hL ha hn hs h (marked_edge hg hx)

theorem raw_price (ha : A.lo<A.hi) (hn : 2≤n) (hs : Schedule A J)
    (hl : A.lo=l) (hu : A.hi=u) (ht : J.sum=τ) (hb : accepted B=true) (hq : 0≤q)
    (hx : middle (n+1)⊆upperSet B q) (h : Lobe.solves D b₀ y₀ α L hL A n J q r) :
    (price B l u τ:ℝ)≤r := by
  obtain ⟨G,hg⟩ := accepted_pair (by omega) hb
  rw [←rational_pair ha (by omega) hs hl hu ht hg]
  exact raw_lower D b₀ y₀ α L hL ha (by omega) hs
    (all_widths (by omega) (Rat.cast_nonneg.mpr hq) Subset.rfl) h (marked_edge hg hx)

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.price_cast
#print axioms Kasumi.InteriorRank.rational_pair
#print axioms Kasumi.InteriorRank.ranked_price
#print axioms Kasumi.InteriorRank.raw_price
