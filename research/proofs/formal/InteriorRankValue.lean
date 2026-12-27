import InteriorRankCompact

/-! For a continuous scalar target on sorted tuples the exact premeasurement minimum is a maximum over one pair. Both the estimator and the adverse pair attain their optima. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

variable {S : Set (Fin n)} {F : (Fin n → ℝ) → ℝ}

def halfGap (F : (Fin n → ℝ) → ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :=
  |F p.1-F p.2|/2

def radius (F : (Fin n → ℝ) → ℝ) (S : Set (Fin n)) (d : ℝ) :=
  sSup (halfGap F '' family S d)

def Accuracy (F : (Fin n → ℝ) → ℝ) (r : ℝ) (f : Fin n → ℝ) (y : ℝ) :=
  |F (ordered f)-y|≤r

theorem accuracy_symm (F : (Fin n → ℝ) → ℝ) (r : ℝ) : SymmetricGoal (Accuracy F r) := by
  intro f g hp y h
  rw [Accuracy,←ordered_perm hp]
  exact h

theorem gap_continuous (hc : ContinuousOn F (domain n)) (S : Set (Fin n)) (d : ℝ) :
    ContinuousOn (halfGap F) (family S d) := by
  have ha : MapsTo Prod.fst (family S d) (domain n) := fun _ hp => hp.1.1.1
  have hb : MapsTo Prod.snd (family S d) (domain n) := fun _ hp => hp.1.1.2
  exact ((hc.comp continuous_fst.continuousOn ha).sub
    (hc.comp continuous_snd.continuousOn hb)).abs.div_const _

theorem gap_max (hc : ContinuousOn F (domain n)) (S : Set (Fin n)) (hd : 0≤d) :
    IsGreatest (halfGap F '' family S d) (radius F S d) := by
  obtain ⟨p,hp,hv⟩ := (compact_pairs S d).exists_isMaxOn (nonempty_pairs S hd)
    (gap_continuous hc S d)
  have he : IsGreatest (halfGap F '' family S d) (halfGap F p) := by
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact hv hq
  rw [radius,he.csSup_eq]
  exact he

theorem gap_bound (hc : ContinuousOn F (domain n)) (hd : 0≤d) (he : Ambiguous S d f g) :
    halfGap F (f,g)≤radius F S d := (gap_max hc S hd).2 ⟨(f,g),he,rfl⟩

theorem adverse (hc : ContinuousOn F (domain n)) (S : Set (Fin n)) (hd : 0≤d) :
    ∃ f g : Fin n → ℝ, Ambiguous S d f g ∧ halfGap F (f,g)=radius F S d := by
  obtain ⟨⟨f,g⟩,hp,he⟩ := (gap_max hc S hd).1
  exact ⟨f,g,hp,he⟩

theorem lower_value (hc : ContinuousOn F (domain n)) (hd : 0≤d)
    (h : Reduced S d (Accuracy F r)) : radius F S d≤r := by
  obtain ⟨f,g,he,hr⟩ := adverse hc S hd
  obtain ⟨hf,hg,hx,hy,hm,hw⟩ := pair_iff.mp he
  obtain ⟨v₀,h₁,h₂⟩ := midpoint hw hf hg hx hy
  obtain ⟨G,hG⟩ := h
  have hu := hG f v₀ h₁
  have hv := hG g v₀ h₂
  rw [Accuracy,ordered_self hf,hm,abs_le] at hu
  rw [Accuracy,ordered_self hg,abs_le] at hv
  rw [←hr,halfGap,div_le_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]

theorem accuracy_iff (hc : ContinuousOn F (domain n)) (hd : 0≤d) :
    Reduced S d (Accuracy F r) ↔ radius F S d≤r := by
  refine ⟨lower_value hc hd,fun hr => ?_⟩
  let lo := fun x (_ : Unit) => F x-r
  let hi := fun x (_ : Unit) => F x+r
  have ho : Overlap S d lo hi := by
    intro f g hf hg hx hy hm he _
    have hh := (gap_bound hc hd (pair_iff.mpr ⟨hf,hg,hx,hy,hm,he⟩)).trans hr
    change |F f-F g|/2≤r at hh
    change F f-r≤F g+r
    linarith only [le_abs_self (F f-F g),hh]
  obtain ⟨G,hG⟩ := box_criterion.mpr ho
  refine ⟨fun w v₀ => G w v₀ (),fun f v₀ h => ?_⟩
  have hh := hG f v₀ h ()
  simp only [Set.mem_Icc,lo,hi] at hh
  rw [Accuracy,abs_le]
  constructor <;> linarith only [hh.1,hh.2]

theorem value_iff (hc : ContinuousOn F (domain n)) (hd : 0≤d) (hs : Retains S d) :
    Raw d (Accuracy F r) ↔ radius F S d≤r :=
  (decision hd hs (accuracy_symm F r)).trans (accuracy_iff hc hd)

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.accuracy_symm
#print axioms Kasumi.InteriorRank.gap_continuous
#print axioms Kasumi.InteriorRank.gap_max
#print axioms Kasumi.InteriorRank.gap_bound
#print axioms Kasumi.InteriorRank.adverse
#print axioms Kasumi.InteriorRank.lower_value
#print axioms Kasumi.InteriorRank.accuracy_iff
#print axioms Kasumi.InteriorRank.value_iff
