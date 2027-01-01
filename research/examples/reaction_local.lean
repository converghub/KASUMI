import reaction_response

/-! At a fixed configuration a change confined to elastic stress has
no instantaneous effect on acceleration in an open region devoid of
shear mass. This says nothing about boundary traces or later motion. -/
noncomputable section
namespace Kasumi.FreeBoundary.Motion
open MeasureTheory Coupled
open scoped RealInnerProductSpace

variable {m : Motion} {b : Body} {t : ℝ}

theorem outside_solid (hp : Continuous (m.pos t)) {a d : m.Acc b t} {q : ℝ}
    (he : ∀ f : Probe, ⟪a-d,probe hp b f⟫ = q * ∫ x, m.tension f.val t x ∂b.shear)
    {U : Set Vec} (hU : IsOpen U) (hs : ∀ᵐ x ∂b.shear, m.pos t x ∉ U) :
    ∀ᵐ y ∂m.current b t, y ∈ U → a y = d y := by
  have hi : Integrable (fun x => (a-d) x) (m.current b t) :=
    (Lp.memLp (a-d)).integrable (by norm_num)
  have hu (v : Vec) :
      ∀ᵐ y ∂m.current b t, y ∈ U → ⟪(a-d) y, eu v⟫ = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hi.inner_const (eu v)).locallyIntegrable.locallyIntegrableOn U)
    intro g hg _ hsub
    let f : Probe := ⟨fun x => g x • v,(hg.of_le (by simp)).smul contDiff_const⟩
    have ht : tsupport f.val ⊆ U :=
      (tsupport_smul_subset_left g (fun _ => v)).trans hsub
    have hz : (∫ x, m.tension f.val t x ∂b.shear) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [hs] with x hx
      have hd := fderiv_of_not_mem_tsupport ℝ (fun h => hx (ht h))
      simp [tension,work,contract,spatial,hd]
    have hj := he f
    rw [probe_inner,hz,mul_zero] at hj
    simpa only [f,map_smul,real_inner_smul_right,smul_eq_mul] using hj
  filter_upwards [ae_all_iff.mpr (fun i : Axis => hu (Pi.single i 1)),Lp.coeFn_sub a d]
    with y hy hd
  intro h
  apply sub_eq_zero.mp
  change (a-d) y = a y - d y at hd
  rw [← hd]
  apply eu.symm.injective
  funext i
  have hj := hy i h
  rw [← eu.apply_symm_apply ((a-d) y),eu_pair] at hj
  simpa [pair,Pi.single_apply] using hj

end Kasumi.FreeBoundary.Motion
end
#print axioms Kasumi.FreeBoundary.Motion.outside_solid
