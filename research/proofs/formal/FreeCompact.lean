import FreeRecovery
import ThermalRisk

/-! Attainment of a worst pair on a compact parameter space. The pair
uses a common list, whose length depends only on the number of readings. -/
noncomputable section
namespace Kasumi.Thermal.Free
open PhaseAffine Finset

variable {X J : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X] [Fintype J]
    {A : J → X → ℝ} {f : X → ℝ} {ε : J → ℝ}

theorem worst (hA : ∀ j, Continuous (A j)) (hf : Continuous f) (he : ∀ j, 0 ≤ ε j) :
    ∃ (z : Budget J → X) (p q : Budget J → ℝ), Prob p ∧ Prob q ∧
      (∀ j, |dot p (A j ∘ z) - dot q (A j ∘ z)| ≤ 2*ε j) ∧
      Dual A ε f (|dot p (f ∘ z) - dot q (f ∘ z)| / 2) := by
  classical
  let S := {p : Budget J → ℝ | Prob p}
  let d := fun (g : X → ℝ) (v : (Budget J → X) × (Budget J → ℝ) × (Budget J → ℝ)) =>
    |dot v.2.1 (g ∘ v.1) - dot v.2.2 (g ∘ v.1)|
  have hd (g : X → ℝ) (hg : Continuous g) : Continuous (d g) := by
    unfold d dot
    simp only [Function.comp_apply]
    fun_prop
  let K := (Set.univ ×ˢ (S ×ˢ S)) ∩ ⋂ j, {v | d (A j) v ≤ 2*ε j}
  have hk : IsCompact K := by
    apply (isCompact_univ.prod (simplex_compact.prod simplex_compact)).inter_right
    exact isClosed_iInter fun j => isClosed_le (hd _ (hA j)) continuous_const
  let z₀ := fun _ : Budget J => Classical.arbitrary X
  let w : Budget J → ℝ := fun i => if i = 0 then 1 else 0
  have hw : Prob w := ⟨fun _ => ite_nonneg zero_le_one le_rfl,by simp [w]⟩
  have hn : K.Nonempty := by
    refine ⟨(z₀,w,w),⟨Set.mem_univ _,hw,hw⟩,Set.mem_iInter.mpr fun j => ?_⟩
    simp [Set.mem_setOf_eq,d,he j]
  obtain ⟨⟨z,p,q⟩,⟨⟨_,hp,hq⟩,hc⟩,hm⟩ := hk.exists_isMaxOn hn (hd _ hf).continuousOn
  refine ⟨z,p,q,hp,hq,Set.mem_iInter.mp hc,
    (finite_test he (div_nonneg (abs_nonneg _) zero_le_two)).mp ?_⟩
  intro u a b ha hb hv
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  have hi : (u,a,b) ∈ K := ⟨⟨Set.mem_univ _,ha,hb⟩,Set.mem_iInter.mpr hv⟩
  exact hm hi

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.worst
