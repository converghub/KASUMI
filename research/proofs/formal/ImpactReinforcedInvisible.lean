import ImpactReinforcedCut

/-! Localized objective perturbations with an arbitrarily small global
first jet. Every queried nonzero level is avoided on an open
neighborhood. On the zero set even unqueried first jets stay fixed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open scoped ContDiff

def jetNorm (S : Material) (F : Mat) := S.W F + ‖S.P F‖

theorem jet_continuous {S : Material} (h : Physical S) : Continuous (jetNorm S) :=
  h.smooth.continuous.add (piola_smooth h.smooth).continuous.norm

theorem jet_nonneg {S : Material} (h : Physical S) (F : Mat) : 0 ≤ jetNorm S F :=
  add_nonneg (h.nonneg _) (norm_nonneg _)

theorem jet_zero {S : Material} (h : Physical S) {F : Mat} (hf : S.W F = 0) : jetNorm S F = 0 := by
  rw [jetNorm,piola_vanishes h.smooth h.nonneg hf,hf,norm_zero,add_zero]

theorem jet_product {A B : Material} (ha : Physical A) (hb : Physical B) (F : Mat) :
    jetNorm (product A B) F ≤ jetNorm A F * jetNorm B F := by
  have hn := norm_add_le (B.W F • A.P F) (A.W F • B.P F)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (ha.nonneg _),abs_of_nonneg (hb.nonneg _)] at hn
  simp only [jetNorm,product]
  linarith only [hn,mul_nonneg (norm_nonneg (A.P F)) (norm_nonneg (B.P F))]

variable {A C : Material} {K : Set Mat} {ε : ℝ}

theorem jet_small (hA : Physical A) (hC : Physical C) (hK : IsCompact K)
    (hc : ∀ F ∉ K, C.W F = 0) (hε : 0 < ε) :
    ∃ s > 0, ∀ d : ℝ, 0 < d → d < s → ∀ F, jetNorm (product C (cut d A)) F < ε := by
  obtain ⟨L,hl⟩ := hK.exists_bound_of_continuousOn (jet_continuous hC).continuousOn
  let B := max 1 L
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨s,hs,hsmall⟩ := cut_small hA hK (show 0 < ε / B / 2 by positivity)
  refine ⟨s,hs,fun d hd hu F => ?_⟩
  have hp := cut_physical hA hd
  by_cases hF : F ∈ K
  · have hb : jetNorm C F ≤ B := (le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.trans_le ((hl F hF).trans (le_max_right _ _)))
    obtain ⟨h₁,h₂⟩ := hsmall d hd hu F hF
    have ha : jetNorm (cut d A) F < ε / B := by
      rw [jetNorm]
      linarith only [h₁,h₂]
    exact (jet_product hC hp F).trans_lt
      ((mul_le_mul_of_nonneg_right hb (jet_nonneg hp F)).trans_lt ((lt_div_iff₀' hB).mp ha))
  have he : (product C (cut d A)).W F = 0 := mul_eq_zero_of_left (hc F hF) _
  rw [jet_zero (physical_product hC hp) he]
  exact hε

def firstJet (S : Material) (F : Mat) := (S.W F,S.P F)

structure Invisible (Q C D : Material) (T : Set Mat) (ε : ℝ) : Prop where
  physical : Physical D
  close : ∀ F, jetNorm D F < ε
  inner : ∀ F, Q.W F = 0 → D.W =ᶠ[𝓝 F] (product C Q).W
  outer : ∀ F ∈ T, Q.W F ≠ 0 → D.W =ᶠ[𝓝 F] fun _ => 0
  fixed : ∀ F, F ∈ T ∨ Q.W F = 0 → firstJet D F = (0,0)

def Separated (A : Material) (T : Set Mat) :=
  ∃ m > 0, ∀ F ∈ T, A.W F ≠ 0 → m ≤ A.W F

theorem separated_finite (hA : Physical A) {T : Set Mat} (ht : T.Finite) : Separated A T := by
  have hs := (ht.subset (inter_subset_left (s := T) (t := {F | A.W F ≠ 0}))).isCompact
  obtain ⟨m,hm,hmin⟩ := hs.exists_forall_le' hA.smooth.continuous.continuousOn
    (a := 0) (fun F hF => lt_of_le_of_ne (hA.nonneg F) (Ne.symm hF.2))
  exact ⟨m,hm,fun F hf hn => hmin F ⟨hf,hn⟩⟩

theorem separated_union {T U : Set Mat} (ht : Separated A T) (hu : Separated A U) :
    Separated A (T ∪ U) := by
  obtain ⟨t,ht,hs⟩ := ht
  obtain ⟨u,hu,hv⟩ := hu
  refine ⟨min t u,lt_min ht hu,fun F hf hn => ?_⟩
  rcases hf with hf|hf
  · exact (min_le_left _ _).trans (hs F hf hn)
  exact (min_le_right _ _).trans (hv F hf hn)

theorem invisible (hA : Physical A) (hC : Physical C) (hK : IsCompact K)
    (hc : ∀ F ∉ K, C.W F = 0) (hε : 0 < ε) {T : Set Mat} (ht : Separated A T) :
    ∃ D, Invisible A C D T ε := by
  obtain ⟨m,hm,hmin⟩ := ht
  obtain ⟨s,hs',hsmall⟩ := jet_small hA hC hK hc hε
  let d := min s (m/2) / 2
  have hd : 0 < d := by unfold d; positivity
  have hu : d < s := (half_lt_self (by positivity : 0 < min s (m/2))).trans_le
    (min_le_left _ _)
  have ho (F : Mat) (hF : F ∈ T) (hn : A.W F ≠ 0) : 2*d < A.W F := by
    have hb : min s (m/2) < m := (min_le_right _ _).trans_lt (half_lt_self hm)
    unfold d
    linarith only [hb,hmin F hF hn]
  let D := product C (cut d A)
  have hp : Physical D := physical_product hC (cut_physical hA hd)
  refine ⟨D,hp,hsmall d hd hu,?_,?_,?_⟩
  · intro F hF
    exact EventuallyEq.rfl.mul (cut_inner hA hd hF)
  · intro F hF hn
    filter_upwards [cut_outer hA hd (ho F hF hn)] with X hx
    change C.W X * (cut d A).W X = 0
    rw [hx,mul_zero]
  intro F hF
  have hz : D.W F = 0 := by
    change C.W F * pulse d (A.W F) = 0
    by_cases he : A.W F = 0
    · rw [he,pulse_inner hd hd.le,mul_zero]
    rw [pulse_outer hd (ho F (hF.resolve_right he) he).le,mul_zero]
  exact Prod.ext hz (piola_vanishes hp.smooth hp.nonneg hz)

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.jet_continuous
#print axioms Kasumi.Impact.Atlas.Reinforced.jet_nonneg
#print axioms Kasumi.Impact.Atlas.Reinforced.jet_zero
#print axioms Kasumi.Impact.Atlas.Reinforced.jet_product
#print axioms Kasumi.Impact.Atlas.Reinforced.jet_small
#print axioms Kasumi.Impact.Atlas.Reinforced.separated_finite
#print axioms Kasumi.Impact.Atlas.Reinforced.separated_union
#print axioms Kasumi.Impact.Atlas.Reinforced.invisible
