import ImpactCoarseFront

/-! Only the occupied volumes on each side of the surface enter the
normal defect. The tangential variances remain separate even for a
skew cut and a nonuniform transported profile. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled MeasureTheory

structure Cut (f : Frame) (μ : Measure Vec) (k : Axis) (D : Front) (s : Set Vec) : Prop where
  measurable : MeasurableSet s
  states : ∀ᵐ p ∂μ, (p ∈ s → f.ρ p = D.a ∧ f.v k p = D.u) ∧
    (p ∉ s → f.ρ p = D.b ∧ f.v k p = D.v)

variable {f : Frame} {μ ν : Measure Vec} {k : Axis} {D : Front} {s : Set Vec}

theorem cut_mono (h : Cut f μ k D s) (e : ν ≤ μ) : Cut f ν k D s :=
  ⟨h.measurable,ae_mono e h.states⟩

theorem cut_integral {g : Vec → ℝ} {l r : ℝ} (hg : Integrable g μ)
    (hs : MeasurableSet s) (he : ∀ᵐ p ∂μ, (p ∈ s → g p = l) ∧ (p ∉ s → g p = r)) :
    (∫ p, g p ∂μ) = μ.real s * l + μ.real sᶜ * r := by
  have a : (∫ p in s, g p ∂μ) = ∫ _ in s, l ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae he] with p hp eqn
    exact eqn.1 hp
  have b : (∫ p in sᶜ, g p ∂μ) = ∫ _ in sᶜ, r ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hs.compl,ae_restrict_of_ae he] with p hp eqn
    exact eqn.2 hp
  rw [←integral_add_compl hs hg,a,b,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]

theorem cut_test (hc : Cut f μ k D s) (g : ℝ → ℝ → ℝ)
    (hi : Integrable (fun p => g (f.ρ p) (f.v k p)) μ) :
    (∫ p, g (f.ρ p) (f.v k p) ∂μ) = μ.real s * g D.a D.u + μ.real sᶜ * g D.b D.v := by
  apply cut_integral hi hc.measurable
  filter_upwards [hc.states] with p hp
  exact ⟨fun h => congrArg₂ g (hp.1 h).1 (hp.1 h).2,
    fun h => congrArg₂ g (hp.2 h).1 (hp.2 h).2⟩

theorem cut_moments (h : Moments f μ) (hc : Cut f μ k D s) :
    massCell f μ = cutMass D (μ.real s) (μ.real sᶜ) ∧
    mean f μ k = (D.a * μ.real s * D.u + D.b * μ.real sᶜ * D.v) /
      cutMass D (μ.real s) (μ.real sᶜ) ∧
    (∫ p, second f k p ∂μ) = D.a * μ.real s * D.u^2 + D.b * μ.real sᶜ * D.v^2 := by
  have hm : massCell f μ = cutMass D (μ.real s) (μ.real sᶜ) := by
    unfold massCell cutMass
    rw [cut_test hc (fun a _ => a) h.density]
    ring
  refine ⟨hm,?_,?_⟩
  · unfold mean impulse
    rw [hm,cut_test hc (· * ·) (h.first k)]
    ring
  unfold second
  rw [cut_test hc (fun a u => a * u^2) (h.square k)]
  ring

theorem cut_variance (h : Moments f μ) (hc : Cut f μ k D s) :
    variance f μ k = jumpCost D (μ.real s) (μ.real sᶜ) := by
  by_cases he : μ = 0
  · simp [he,variance,jumpCost,Measure.real]
  obtain ⟨hm,hv,hs⟩ := cut_moments h hc
  have hp := mass_pos h he
  rw [hm] at hp
  rw [variance_formula h k,hs,hm,hv,jumpCost]
  field_simp
  unfold cutMass
  ring

theorem cut_bound [IsFiniteMeasure μ] (h : Moments f μ) (hc : Cut f μ k D s) :
    variance f μ k ≤ peak D * μ.real Set.univ := by
  rw [cut_variance h hc,←measureReal_add_measureReal_compl hc.measurable]
  exact jump_bound _ measureReal_nonneg measureReal_nonneg

theorem one_velocity (h : Moments f μ) (k : Axis) (v : ℝ) (he : ∀ᵐ p ∂μ, f.v k p = v) :
    variance f μ k = 0 := by
  have hu := oscillation_bound h k v 0 (he.mono fun _ a => by simp [a])
  exact le_antisymm (by simpa using hu) (variance_nonneg h k)

theorem axial_cut (h : Moments f μ) (hc : Cut f μ 0 D s) (hz : ∀ᵐ p ∂μ, f.v 1 p = 0) :
    resolved f μ - thermalCell f μ =
      jumpCost D (μ.real s) (μ.real sᶜ) + variance f μ 2 := by
  rw [conservative_identity h,hidden,Fin.sum_univ_three,cut_variance h hc,
    one_velocity h 1 0 hz,add_zero]

theorem axial_bound [IsFiniteMeasure μ] (h : Moments f μ) (hc : Cut f μ 0 D s)
    (hz : ∀ᵐ p ∂μ, f.v 1 p = 0) (c r : ℝ) (hr : ∀ᵐ p ∂μ, |f.v 2 p - c| ≤ r) :
    jumpCost D (μ.real s) (μ.real sᶜ) ≤ resolved f μ - thermalCell f μ ∧
    resolved f μ - thermalCell f μ ≤ peak D * μ.real Set.univ + massCell f μ * r^2 / 2 := by
  rw [axial_cut h hc hz]
  exact ⟨le_add_of_nonneg_right (variance_nonneg h 2),add_le_add
    ((cut_variance h hc).symm.le.trans (cut_bound h hc)) (oscillation_bound h 2 c r hr)⟩

theorem mixed_positive (h : Moments f μ) (hc : Cut f μ k D s)
    (hj : D.u ≠ D.v) (hl : 0 < μ.real s) (hr : 0 < μ.real sᶜ) :
    thermalCell f μ < resolved f μ := by
  rw [←sub_pos,conservative_identity h]
  have hv : 0 < variance f μ k := by
    rw [cut_variance h hc]
    exact (jump_positive D hl.le hr.le hj).mpr ⟨hl,hr⟩
  exact hv.trans_le (Finset.single_le_sum (f := variance f μ)
    (fun j _ => variance_nonneg h j) (Finset.mem_univ k))

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.cut_mono
#print axioms Kasumi.Impact.Coarse.cut_integral
#print axioms Kasumi.Impact.Coarse.cut_test
#print axioms Kasumi.Impact.Coarse.cut_moments
#print axioms Kasumi.Impact.Coarse.cut_variance
#print axioms Kasumi.Impact.Coarse.cut_bound
#print axioms Kasumi.Impact.Coarse.one_velocity
#print axioms Kasumi.Impact.Coarse.axial_cut
#print axioms Kasumi.Impact.Coarse.axial_bound
#print axioms Kasumi.Impact.Coarse.mixed_positive
