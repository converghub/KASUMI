import ImpactArmourThreshold

/-! Entropy relaxation attains the acoustic lower bound for every fixed
heat capacity label. Thus the critical weight is independent of that
label, and the unstable side has an explicit family of perturbations
once a maximizing pair of directions is chosen. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Armour
open Coupled PhaseAffine CrystalStability

variable (f : Fluid) {k J ρ₀ : ℝ}

theorem relaxed_curvature {h : ℝ} (hh : 0 < h) (k G : ℝ) (hJ : 0 < J)
    (hρ : f.ρ * J = ρ₀) (a b : Vec) :
    ∃ c : ℝ, ∀ w : ℝ, deriv (deriv (rankLine w f hh k J G ρ₀ a b c)) 0 =
      form w k (volumeModulus f J) J G a b := by
  let r := jacRate (tilt J G) a b / J
  let c := (f.g.γ - 1) * r * f.g.cv / h
  have he : thermalSquare f h r c = 0 := by
    unfold thermalSquare c
    rw [div_mul_cancel₀ _ hh.ne',mul_div_cancel_right₀ _ f.g.capacity.ne',sub_self]
    ring
  refine ⟨c,fun w => ?_⟩
  rw [(rank_second w f hh k G hJ hρ a b c).deriv,he,add_zero]

theorem rank_threshold (hk : 0 < k) (hJ : 0 < J) (hρ : f.ρ * J = ρ₀) (G : ℝ) :
    ∃ r : ℝ, |G| / (2*J^2) ≤ r ∧
      (∀ w : ℝ, RankStrong w f k J G ρ₀ ↔ r < w) ∧
      ∃ a ∈ directions, ∃ b ∈ directions, ∀ {h : ℝ} (hh : 0 < h), ∃ c : ℝ,
        deriv (deriv (rankLine r f hh k J G ρ₀ a b c)) 0 = 0 ∧
        ∀ w < r, deriv (deriv (rankLine w f hh k J G ρ₀ a b c)) 0 < 0 := by
  have hK : 0 < volumeModulus f J :=
    div_pos (mul_pos f.P_pos (inv_pos.mpr f.density)) (sq_pos_of_pos hJ)
  obtain ⟨r,hr,_,⟨a,ha,b,hb,hp,he⟩,hc⟩ := threshold hk hK hJ G
  refine ⟨r,hr,fun w => ?_,a,ha,b,hb,fun {h} hh => ?_⟩
  · constructor
    · intro hs
      obtain ⟨c,hl⟩ := relaxed_curvature f one_pos k G hJ hρ a b
      have hq := hs one_pos a b c (Or.inl ⟨direction_ne ha,direction_ne hb⟩)
      rw [hl] at hq
      apply lt_of_not_ge
      intro hw
      exact (lt_irrefl (0 : ℝ)) ((hq.trans_le (form_mono hw hk.le le_rfl a b)).trans_eq he)
    intro hw
    obtain ⟨m,hm,hs⟩ := (hc w).mpr hw
    exact rank_strong w f hJ hρ hm hs
  obtain ⟨c,hl⟩ := relaxed_curvature f hh k G hJ hρ a b
  refine ⟨c,(hl r).trans he,fun w hw => ?_⟩
  rw [hl,←he]
  exact add_lt_add_left (mul_lt_mul_of_pos_right hw hp) _

theorem rank_necessary {w G : ℝ} (hk : 0 < k) (hJ : 0 < J) (hρ : f.ρ * J = ρ₀)
    (hs : RankStrong w f k J G ρ₀) : |G| < 2*w*J^2 := by
  obtain ⟨r,hr,he,_⟩ := rank_threshold f hk hJ hρ G
  have hn := (div_lt_iff₀ (by positivity : 0 < 2*J^2)).mp (hr.trans_lt ((he w).mp hs))
  linarith only [hn]

theorem no_global_weight (hk : 0 < k) (hJ : 0 < J) (hρ : f.ρ * J = ρ₀) :
    ¬ ∃ w : ℝ, ∀ G : ℝ, RankStrong w f k J G ρ₀ := by
  rintro ⟨w,hs⟩
  exact (not_lt_of_ge (le_abs_self _)) (rank_necessary f hk hJ hρ (hs (2*w*J^2)))

end Kasumi.Impact.Atlas.Rail.Armour
#print axioms Kasumi.Impact.Atlas.Rail.Armour.relaxed_curvature
#print axioms Kasumi.Impact.Atlas.Rail.Armour.rank_threshold
#print axioms Kasumi.Impact.Atlas.Rail.Armour.rank_necessary
#print axioms Kasumi.Impact.Atlas.Rail.Armour.no_global_weight
