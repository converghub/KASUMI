import medium_ann_material_loss

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set

variable {b t L A : ℝ}

theorem liquid_energy_integral (hb : 0 < b) (ht : 0 < t) (hL : 0 < L) (P ρl α μ : ℝ) :
    (∫ y in (0:ℝ)..L, deriv (fun s => ρl/2*(radial b s (radius b s y))^2) t) =
      (rate b t*liquidT b t P ρl α μ (radius b t L) - thermalPart b t α μ L) -
      (rate b t*liquidT b t P ρl α μ (radius b t 0) - thermalPart b t α μ 0) := by
  have hy (y : ℝ) (h : y ∈ uIcc 0 L) : 0 ≤ y := by
    rw [uIcc_of_le hL.le] at h
    exact h.1
  have hc : ContinuousOn (fun y => deriv (fun s => ρl/2*(radial b s (radius b s y))^2) t)
      (uIcc 0 L) := (radial_continuity hb ht hy ρl 0).1.congr
        (fun y h => (radial_kinetic hb ht (hy y h) ρl).deriv)
  have hd (y : ℝ) (h : y ∈ uIcc 0 L) :
      HasDerivAt (fun u => rate b t*liquidT b t P ρl α μ (radius b t u) - thermalPart b t α μ u)
        (deriv (fun s => ρl/2*(radial b s (radius b s y))^2) t) y := by
    rw [(radial_kinetic hb ht (hy y h) ρl).deriv]
    refine ((liquid_flux hb ht (hy y h) P ρl α μ).sub
      (thermal_rate hb ht (hy y h) α μ)).congr_deriv ?_
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable

theorem solid_energy_integral (hb : 0 < b) (ht : 0 < t) (hL : 0 < L) (hA : 0 < A)
    (P ρl ρs α μ G η : ℝ) :
    (∫ y in L..(L+A), deriv (fun s => ρs/2*(radial b s (radius b s y))^2 + stored b s G y) t) =
      (rate b t*solidT b t P L ρl ρs α μ G η (radius b t (L+A)) - thermalPart b t 0 η (L+A)) -
      (rate b t*solidT b t P L ρl ρs α μ G η (radius b t L) - thermalPart b t 0 η L) := by
  have hy (y : ℝ) (h : y ∈ uIcc L (L+A)) : 0 ≤ y := by
    rw [uIcc_of_le (le_add_of_nonneg_right hA.le)] at h
    exact hL.le.trans h.1
  have hdens (y : ℝ) (h : y ∈ uIcc L (L+A)) :=
    ((radial_kinetic hb ht (hy y h) ρs).add (elastic_power hb ht (hy y h) G)).deriv
  obtain ⟨hk,hg⟩ := radial_continuity hb ht hy ρs G
  have hc : ContinuousOn (fun y => deriv
      (fun s => ρs/2*(radial b s (radius b s y))^2 + stored b s G y) t)
      (uIcc L (L+A)) := (hk.add hg).congr hdens
  have hd (y : ℝ) (h : y ∈ uIcc L (L+A)) :
      HasDerivAt (fun u => rate b t*solidT b t P L ρl ρs α μ G η (radius b t u) -
        thermalPart b t 0 η u)
        (deriv (fun s => ρs/2*(radial b s (radius b s y))^2 + stored b s G y) t) y := by
    refine ((solid_flux hb ht (hy y h) P L ρl ρs α μ G η).sub
      (thermal_rate hb ht (hy y h) 0 η)).congr_deriv ?_
    exact (by simp [drag] : _ = _).trans (hdens y h).symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable

/-- Integrated radial mechanical balance per unit angle and axial length.
The integrals contain material time derivatives at fixed area label. -/
def RadialBudget (b t P L A ρl ρs α μ G η : ℝ) : Prop :=
  let H := rate b t
  let q := face b t
  let rL := radius b t L
  let rO := radius b t (L+A)
  (∫ y in (0:ℝ)..L, deriv (fun s => ρl/2*(radial b s (radius b s y))^2) t) +
  (∫ y in L..(L+A), deriv (fun s => ρs/2*(radial b s (radius b s y))^2 + stored b s G y) t) +
  α*H^2*(Real.log rL-Real.log q) + 2*μ*H^2*(1/q^2-1/rL^2) + 2*η*H^2*(1/rL^2-1/rO^2) =
  H*solidT b t P L ρl ρs α μ G η rO + H*P*t^4

theorem radial_budget (hb : 0 < b) (ht : 0 < t) (hL : 0 < L) (hA : 0 < A)
    (P ρl ρs α μ G η : ℝ) : RadialBudget b t P L A ρl ρs α μ G η := by
  have laws := material_laws hb ht hL P ρl ρs α μ G η
  dsimp only [RadialBudget]
  rw [liquid_energy_integral hb ht hL P ρl α μ,
    solid_energy_integral hb ht hL hA P ρl ρs α μ G η, laws.bond]
  unfold thermalPart
  rw [laws.gasContact.1,laws.gasContact.2.2]
  ring

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.liquid_energy_integral
#print axioms Kasumi.FreeBoundary.Medium.Annulus.solid_energy_integral
#print axioms Kasumi.FreeBoundary.Medium.Annulus.radial_budget
