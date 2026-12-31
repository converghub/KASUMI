import ImpactPriceDual

/-! Attainment on a finite noise cube, even for infinite dimensional hidden signals. -/
noncomputable section
namespace Kasumi.Impact.Price
open Set Filter
open scoped Topology
open Envelope.Observation (row decomposition)

variable {X I N : Type*} [AddCommGroup X] [Module ℝ X] [Fintype I] [Fintype N]
variable (A : X →ₗ[ℝ] I → ℝ) (q : X →ₗ[ℝ] ℝ)
variable (B : (N → ℝ) →ₗ[ℝ] I → ℝ) (z : (N → ℝ) →ₗ[ℝ] ℝ)

variable {r : ℝ}

omit [Fintype I] in
theorem normalize
    (h : ∀ x ξ, A x = B ξ → ‖ξ‖ ≤ 1 → q x - z ξ ≤ r) :
    bounded A q B z r := by
  have up (x : X) (ξ : N → ℝ) (hx : A x = B ξ) : q x - z ξ ≤ r * ‖ξ‖ := by
    by_cases he : ξ = 0
    · subst ξ
      have hh : q x ≤ 0 := by
        by_contra! hp
        let c := (r+1)/q x
        have hm : A (c • x) = B 0 := by rw [map_smul,hx,map_zero,smul_zero]
        have hc := h _ _ hm (by simp)
        rw [map_smul,map_zero,sub_zero,smul_eq_mul] at hc
        unfold c at hc
        rw [div_mul_cancel₀ _ hp.ne'] at hc
        exact not_le.mpr (lt_add_one r) hc
      simpa using hh
    have hn := norm_pos_iff.mpr he
    have hm : A (‖ξ‖⁻¹ • x) = B (‖ξ‖⁻¹ • ξ) := by rw [map_smul,map_smul,hx]
    have hc := h _ _ hm (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne'])
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,←mul_sub,←div_eq_inv_mul] at hc
    exact (div_le_iff₀ hn).mp hc
  intro x ξ hx
  have hl := up (-x) (-ξ) (by rw [map_neg,map_neg,hx])
  rw [map_neg,map_neg,norm_neg] at hl
  exact abs_le.mpr ⟨by linarith only [hl],up x ξ hx⟩

def peak (r : ℝ) := ∃ x ξ, A x = B ξ ∧ ‖ξ‖ ≤ 1 ∧ q x - z ξ = r

theorem maximum {c : I → ℝ} (hc : exactOn A q c) :
    ∃ r, 0 ≤ r ∧ bounded A q B z r ∧ peak A q B z r := by
  let S := Metric.closedBall (0 : N → ℝ) 1 ∩ B ⁻¹' (LinearMap.range A : Set (I → ℝ))
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right
    ((LinearMap.range A).closed_of_finiteDimensional.preimage B.continuous_of_finiteDimensional)
  have h₀ : (0:N → ℝ) ∈ S :=
    ⟨Metric.mem_closedBall_self zero_le_one,⟨0,by rw [map_zero,map_zero]⟩⟩
  obtain ⟨ξ,⟨hξ,x,hx⟩,hmax⟩ := hs.exists_isMaxOn ⟨0,h₀⟩
    (gap B z c).continuous_of_finiteDimensional.continuousOn
  have hr : gap B z c 0 ≤ gap B z c ξ := hmax h₀
  rw [map_zero] at hr
  refine ⟨_,hr,normalize A q B z (fun y η hy hn => ?_),x,ξ,hx,?_,?_⟩
  · rw [hc,hy,←gap_eq]
    exact hmax ⟨by simpa [Metric.mem_closedBall] using hn,⟨y,hy⟩⟩
  · simpa [Metric.mem_closedBall] using hξ
  rw [hc,hx,gap_eq]

theorem sharp (h : ∃ c, exactOn A q c) :
    ∃ c, exactOn A q c ∧ peak A q B z (charge B z c) ∧
      ∀ r, price A q B z r ↔ charge B z c ≤ r := by
  obtain ⟨_,ha⟩ := h
  obtain ⟨r,hr,hb,x,ξ,he,hn,hp⟩ := maximum A q B z ha
  have hl {u} (hu : price A q B z u) : r ≤ u := by
    have h₀ : 0 ≤ u := by
      obtain ⟨_,_,hc⟩ := hu
      exact (fee_nonneg _).trans hc
    rw [←hp]
    exact (le_abs_self _).trans <| (sound A q B z hu _ _ he).trans <|
      mul_le_of_le_one_right h₀ hn
  obtain ⟨c,hc,hprice⟩ := certificate A q B z hr hb
  have heq := hprice.antisymm (hl ⟨c,hc,le_rfl⟩)
  exact ⟨c,hc,⟨x,ξ,he,hn,hp.trans heq.symm⟩,fun _ =>
    ⟨fun h => hprice.trans (hl h),fun h => ⟨c,hc,h⟩⟩⟩

end Kasumi.Impact.Price
#print axioms Kasumi.Impact.Price.normalize
#print axioms Kasumi.Impact.Price.maximum
#print axioms Kasumi.Impact.Price.sharp
