import ThermalDual

/-! A finite worst-case pair exists even at zero tolerance. Both sides
of the certificate can thus be checked without an infimum gap. -/
noncomputable section
namespace Kasumi.Thermal
open Finset PhaseAffine

variable {I J : Type*} [Fintype I]

theorem simplex_compact : IsCompact {p : I → ℝ | Prob p} := by
  have he : IsClosed {p : I → ℝ | ∑ i, p i = 1} := isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_Icc (a:=(0 : I → ℝ)) (b:=1)).of_isClosed_subset
  · exact isClosed_Ici.inter he
  intro p hp
  exact ⟨hp.1,single hp⟩

def contrasts (A : J → I → ℝ) (ε : J → ℝ) :=
  {p : I → ℝ | Prob p} ×ˢ {q : I → ℝ | Prob q} ∩
    ⋂ j, {s : (I → ℝ) × (I → ℝ) | |see A s.1 j - see A s.2 j| ≤ 2*ε j}

theorem contrasts_compact (A : J → I → ℝ) (ε : J → ℝ) : IsCompact (contrasts A ε) := by
  apply (simplex_compact.prod simplex_compact).inter_right
  exact isClosed_iInter fun j => isClosed_le (by unfold see dot; fun_prop) continuous_const

theorem attained [Nonempty I] (A : J → I → ℝ) (ε : J → ℝ) (f : I → ℝ)
    (he : ∀ j, 0 ≤ ε j) :
    ∃ p q, Prob p ∧ Prob q ∧ (∀ j, |see A p j - see A q j| ≤ 2*ε j) ∧
      PairBound A ε f (|dot p f - dot q f|/2) := by
  classical
  let u : I → ℝ := fun i => if i = Classical.arbitrary I then 1 else 0
  have hu : Prob u := by
    refine ⟨fun i => ?_,by simp [u]⟩
    unfold u
    split <;> norm_num
  have hn : (contrasts A ε).Nonempty := by
    refine ⟨(u,u),⟨hu,hu⟩,Set.mem_iInter.mpr fun j => ?_⟩
    simp [he j]
  let dist := fun s : (I → ℝ) × (I → ℝ) => |dot s.1 f - dot s.2 f|
  have hd : Continuous dist := by unfold dist dot; fun_prop
  obtain ⟨⟨p,q⟩,⟨⟨hp,hq⟩,hs⟩,hm⟩ :=
    (contrasts_compact A ε).exists_isMaxOn hn hd.continuousOn
  refine ⟨p,q,hp,hq,fun j => Set.mem_iInter.mp hs j,?_⟩
  intro a b ha hb hab
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  have hc : (a,b) ∈ contrasts A ε := ⟨⟨ha,hb⟩,Set.mem_iInter.mpr hab⟩
  exact hm hc

end Kasumi.Thermal
#print axioms Kasumi.Thermal.simplex_compact
#print axioms Kasumi.Thermal.contrasts_compact
#print axioms Kasumi.Thermal.attained
