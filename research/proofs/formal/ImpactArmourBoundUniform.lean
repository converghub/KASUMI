import ImpactArmourBoundMetric

/-! The difference between the chosen weight and the upper bound on
the critical weight yields a coercivity margin for any bounded stretch
interval with positive lower endpoint. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Armour
open Coupled PhaseAffine CrystalStability

def certifiedWeight {F : Type*} [Field F] [LinearOrder F] (k K j M : F) :=
  weightCeiling k K j M + min k K / (2*k)
def certifiedMargin {F : Type*} [Field F] [LinearOrder F] (k K j u M : F) :=
  min k K / frameFactor j u M

variable {k K j u M J G L v c : ℝ}

theorem gap_coercive (hk : 0 < k) (hK : 0 < K) (hj : 0 < j) (hJ : j ≤ J)
    (hu : J ≤ u) (hg : |G| ≤ M) (hL : K ≤ L) (hc : 0 ≤ c) (h₁ : c ≤ k)
    (h₂ : c ≤ K) (hv : c ≤ 2*k*(v - weightCeiling k K j M)) :
    Coercive v (c / frameFactor j u M) k L J G := by
  intro a b
  apply le_trans _ (form_mono (le_refl v) hk.le hL a b)
  have hp := frame_factor_pos j u M
  have hm := mul_le_mul_of_nonneg_left (frame_estimate hj hJ hu hg a b)
    (div_nonneg hc hp.le)
  rw [←mul_assoc (c / frameFactor j u M) (frameFactor j u M),
    div_mul_cancel₀ _ hp.ne'] at hm
  have hs := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (crossRate (tilt J G) a b 1 2))
  have hl := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (jacRate (tilt J G) a b))
  have ht := mul_le_mul_of_nonneg_right hv (square_nonneg (tangent J G a b))
  have hw := ceiling_estimate hk hK hj hJ hg a b
  unfold form penalty at hw ⊢
  linarith only [hm,hs,hl,ht,hw]

theorem explicit_uniform (hk : 0 < k) (hK : 0 < K) (hj : 0 < j) (u M : ℝ) :
    0 < certifiedWeight k K j M ∧ 0 < certifiedMargin k K j u M ∧
    ∀ v ≥ certifiedWeight k K j M, ∀ J ∈ Set.Icc j u, ∀ G : ℝ, |G| ≤ M →
      ∀ L ≥ K, Coercive v (certifiedMargin k K j u M) k L J G := by
  have h := lt_min hk hK
  have hp := mul_pos zero_lt_two hk
  refine ⟨add_pos_of_nonneg_of_pos (weight_ceiling_nonneg _ _ _ _) (div_pos h hp),
    div_pos h (frame_factor_pos _ _ _),fun v hv J hJ G hg L hL => ?_⟩
  apply gap_coercive hk hK hj hJ.1 hJ.2 hg hL h.le (min_le_left _ _) (min_le_right _ _)
  rw [mul_comm,←div_le_iff₀ hp]
  unfold certifiedWeight at hv
  linarith only [hv]

/-- The bulk modulus used for the ceiling can be a common lower bound
for an entire family of thermodynamic states. -/
theorem rank_above_ceiling (f : Fluid) {ρ₀ : ℝ} (hk : 0 < k) (hK : 0 < K) (hj : 0 < j)
    (hJ : j ≤ J) (hg : |G| ≤ M) (hL : K ≤ volumeModulus f J) (hρ : f.ρ * J = ρ₀)
    (hv : weightCeiling k K j M < v) : RankStrong v f k J G ρ₀ := by
  have hp := mul_pos (mul_pos zero_lt_two hk) (sub_pos.mpr hv)
  have hc := lt_min (lt_min hk hK) hp
  apply rank_strong v f (hj.trans_le hJ) hρ (div_pos hc (frame_factor_pos j J M))
  exact gap_coercive hk hK hj hJ le_rfl hg hL hc.le
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    (min_le_right _ _)

theorem threshold_interval (f : Fluid) {ρ₀ : ℝ} (hk : 0 < k) (hK : 0 < K) (hj : 0 < j)
    (hJ : j ≤ J) (hg : |G| ≤ M) (hL : K ≤ volumeModulus f J) (hρ : f.ρ * J = ρ₀) :
    ∃ r : ℝ, |G|/(2*J^2) ≤ r ∧ r ≤ weightCeiling k K j M ∧
      ∀ w : ℝ, RankStrong w f k J G ρ₀ ↔ r < w := by
  obtain ⟨r,hr,he,_⟩ := rank_threshold f hk (hj.trans_le hJ) hρ G
  refine ⟨r,hr,le_of_not_gt ?_,he⟩
  intro hv
  exact (lt_irrefl r) ((he r).mp (rank_above_ceiling f hk hK hj hJ hg hL hρ hv))

end Kasumi.Impact.Atlas.Rail.Armour
#print axioms Kasumi.Impact.Atlas.Rail.Armour.gap_coercive
#print axioms Kasumi.Impact.Atlas.Rail.Armour.explicit_uniform
#print axioms Kasumi.Impact.Atlas.Rail.Armour.rank_above_ceiling
#print axioms Kasumi.Impact.Atlas.Rail.Armour.threshold_interval
