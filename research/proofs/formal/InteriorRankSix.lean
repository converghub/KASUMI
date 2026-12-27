import InteriorRankHeat

/-! Direct transfer from rank observations to the six outputs. The estimated sum is the exact stopped projected change. -/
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

def WithRanks (A : Buried.Range) (J : List ℝ) (S : Set (Fin (n+1))) (d r : ℝ) :=
  ∃ Z : History A n → (S → ℝ) → Components,
    ∀ (T : Train A) v₀, T.points.length=n+1 → Reports d (unpack (n+1) (Lobe.units T)) v₀ →
    Within r (exactTerms D α L hL b₀ y₀ T J) (Z (history D b₀ y₀ α L hL T n) v₀)

def sixTerms (J : List ℝ) (Z : History A n) (E : ℝ) :=
  assemble A (n+1) J E (inflow Z J.sum) (changeExact A J.sum)

theorem sum_closed (J : List ℝ) (Z : History A n) (E : ℝ) :
    closeSum (sixTerms J Z E)=(n+1:ℕ)*changeU A Method.predictor J := by
  simp only [closeSum,sixTerms,assemble,iterError]
  ring

theorem six_exact (ha : A.lo<A.hi) (hn : 1≤n) (hl : T.points.length=n+1)
    (hs : Schedule A J) (E : ℝ) :
    Within r (exactTerms D α L hL b₀ y₀ T J) (sixTerms J (history D b₀ y₀ α L hL T n) E) ↔
    Accuracy (heat A J.sum) r (unpack (n+1) (Lobe.units T)) E := by
  rw [exact_direct D α L hL b₀ y₀ T hs,sixTerms,hl,
    observed_inflow D b₀ y₀ α L hL hn hl,PressureScan.ideal_error,
    row_heat D b₀ y₀ α L hL ha hl (allowed_time hs),Accuracy]

theorem six_bound (ha : A.lo<A.hi) (hn : 1≤n) (hs : Schedule A J) (hd : 0≤d)
    (hr : radius (heat A J.sum) S d≤r) : WithRanks D b₀ y₀ α L hL A J S d r := by
  obtain ⟨G,hG⟩ := (accuracy_iff (heat_continuous A J.sum _) hd).mpr hr
  refine ⟨fun Z v₀ => sixTerms J Z (G (samples Z) v₀),fun T v₀ hl hv => ?_⟩
  rw [six_exact D b₀ y₀ α L hL ha hn hl hs,decoded_sums _ _ _ _ _ _ hl]
  exact hG _ _ hv

theorem from_ranks (h : WithRanks D b₀ y₀ α L hL A J S d r) :
    Lobe.solves D b₀ y₀ α L hL A n J d r := by
  obtain ⟨Z,hZ⟩ := h
  exact ⟨fun u V => Z u (fun i => ordered (unpack (n+1) V) i),
    fun T V hl hv => hZ T _ hl (measured_ranks S (decode_covers hl hv))⟩

theorem ranked_lower (ha : A.lo<A.hi) (hn : 1≤n) (hs : Schedule A J)
    (h : WithRanks D b₀ y₀ α L hL A J S d r) (he : Ambiguous S d F G) :
    halfGap (heat A J.sum) (F,G)≤r := by
  obtain ⟨hf,hg,hx,hy,hm,hw⟩ := pair_iff.mp he
  obtain ⟨v₀,h₁,h₂⟩ := midpoint hw hf hg hx hy
  obtain ⟨Z,hZ⟩ := h
  have hh := same_information D b₀ y₀ α L hL (occurs A hx hy hm) hn
  have hu := (hZ _ v₀ (train_count A hx) (by rw [train_units ha,unpack_row];exact h₁)).shock
  have hv := (hZ _ v₀ (train_count A hy) (by rw [train_units ha,unpack_row];exact h₂)).shock
  simp only [exactTerms,actual_heat D b₀ y₀ α L hL A _ (allowed_time hs),hh,abs_le] at hu hv
  rw [halfGap,div_le_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.sum_closed
#print axioms Kasumi.InteriorRank.six_exact
#print axioms Kasumi.InteriorRank.six_bound
#print axioms Kasumi.InteriorRank.from_ranks
#print axioms Kasumi.InteriorRank.ranked_lower
