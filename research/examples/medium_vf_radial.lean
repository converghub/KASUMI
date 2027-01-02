import medium_vf_gas_energy
import medium_vf_grid_limit

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
open Set Filter
open scoped Topology NNReal


variable {d : LoadModel} {c : ℝ}

def continuousMechanical (d : LoadModel) (c a κ β s : ℝ) (F : ℝ → ℝ) (t : ℝ) :=
  gasTotal c a κ F t - gasInternal c a κ t +
    shellStore d (scale c t) (c*t) + d.ρs*d.A*(sleeveSpeed d β s t)^2/2

theorem continuous_mechanical_rate {F : ℝ → ℝ} (hd : ShellPositive d) (hc : 0 < c)
    (hF : Continuous F) (a κ β s t : ℝ) :
    HasDerivAt (continuousMechanical d c a κ β s F)
      (-exterior d c a κ t*(c*t)+β*s*(sleeveSpeed d β s t+s)-gasCompression c a κ t -
        ∑ i, powers d c κ β s t i) t := by
  have hv : HasDerivAt (fun u => c*u) c t := by
    simpa using (hasDerivAt_id' t).const_mul c
  have hu : HasDerivAt (scale c) (2*(c*t)) t := by
    rw [← mul_assoc]
    exact gas_scale_rate c t
  have e := (gas_total_rate hc hF a κ t).sub (gas_internal_rate hc a κ t)
  have w := shell_rate (h := fun u => c*u) hd (scale_pos hc t) hu hv
  refine ((e.add w).add (sleeve_power hd β s t)).congr_deriv ?_
  simp [Fin.sum_univ_succ,powers,exterior]
  ring

theorem continuous_contact (hd : ShellPositive d) (hb : 0 < d.b) (hc : 0 < c)
    (a κ β s t : ℝ) :
    ∃ T U, LoadBalance d (scale c t) (c*t) c (effective c a κ t (1/2))
      (effective c a κ t (1/2) - exterior d c a κ t) T U ∧
      ShellLocal d (scale c) (fun u => c*u) t c T U ∧ SleeveLaws d (scale c t) β s t := by
  obtain ⟨T,U,h⟩ := (load_reduction hd.hL hd.hA (scale_pos hc t) (c*t) c
    (effective c a κ t (1/2)) (effective c a κ t (1/2) - exterior d c a κ t)).mpr
      (by unfold exterior; ring)
  refine ⟨T,U,h, shell_local hd (scale_pos hc t) ?_ ?_ h,sleeve_laws hd hb (scale_pos hc t) β s t⟩
  · rw [← mul_assoc]
    exact gas_scale_rate c t
  · simpa using (hasDerivAt_id' t).const_mul c

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.continuous_mechanical_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.continuous_contact
