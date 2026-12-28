import ContinuumModel
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Distributional balance on the open time half-space. Every C¹ test
compactly supported in the interior is allowed. No separability is assumed. -/
noncomputable section
namespace Kasumi.Continuum
open MeasureTheory Set Filter Finset

abbrev Event := ℝ × X
def direction4 : Slot → Event
  | none => (1,0)
  | some b => (0,fun a => if a=b then 1 else 0)

structure Probe where
  val : Event → ℝ
  smooth : ContDiff ℝ 1 val
  small : HasCompactSupport val
  interior : ∀ z ∈ tsupport val, 0 < z.1

def Probe.diff (φ : Probe) (b : Slot) (z : Event) := fderiv ℝ φ.val z (direction4 b)

def interiorCont (f : Event → ℝ) := ∀ z : Event, 0 < z.1 → ContinuousAt f z

theorem diff_support (φ : Probe) (b : Slot) : tsupport (φ.diff b) ⊆ tsupport φ.val := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  exact hz (by simp [Probe.diff,fderiv_of_not_mem_tsupport ℝ hn])

variable (μ : Measure Event) [μ.IsAddHaarMeasure]

theorem weighted {f ψ : Event → ℝ} (hf : interiorCont f)
    (hp : Continuous ψ) (hc : HasCompactSupport ψ)
    (hi : ∀ z ∈ tsupport ψ, 0 < z.1) :
    Integrable (fun z => f z * ψ z) μ := by
  have h : Continuous (fun z => f z * ψ z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ tsupport ψ
    · exact (hf z (hi z hz)).mul hp.continuousAt
    have he : ψ =ᶠ[nhds z] 0 := not_mem_tsupport_iff_eventuallyEq.mp hz
    exact EventuallyEq.continuousAt (y:=0) (he.mono fun y hy => by simp [hy])
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.mul_left hc)

def TestBalance (F : Slot → Event → ℝ) (S : Event → ℝ) (φ : Probe) : Prop :=
  let kernel := fun z => (∑ b, F b z * φ.diff b z) + S z * φ.val z
  Integrable kernel μ ∧ (∫ z, kernel z ∂μ) = 0

theorem integrate_slot (φ : Probe) (b : Slot) (f r : Event → ℝ)
    (hf : interiorCont f) (hr : interiorCont r)
    (hd : ∀ z : Event, 0 < z.1 → HasLineDerivAt ℝ f (r z) z (direction4 b)) :
    let k := fun z => f z * φ.diff b z + r z * φ.val z
    Integrable k μ ∧ (∫ z, k z ∂μ) = 0 := by
  let v := direction4 b
  let p := fun z => f z * φ.val z
  let k := fun z => f z * φ.diff b z + r z * φ.val z
  have hc : HasCompactSupport (φ.diff b) :=
    IsCompact.of_isClosed_subset φ.small (isClosed_tsupport _) (diff_support φ b)
  have hi : Integrable k μ :=
    (weighted μ hf ((φ.smooth.continuous_fderiv le_rfl).clm_apply continuous_const) hc
      (fun z h => φ.interior z (diff_support φ b h))).add
      (weighted μ hr φ.smooth.continuous φ.small φ.interior)
  have hp : Integrable p μ := weighted μ hf φ.smooth.continuous φ.small φ.interior
  have hg (z : Event) : HasLineDerivAt ℝ p (k z) z v := by
    by_cases h : 0 < z.1
    · have hφ := ((φ.smooth.differentiable le_rfl z).hasFDerivAt).hasLineDerivAt v
      have h₁ := hd z h
      unfold HasLineDerivAt at hφ h₁ ⊢
      simpa [p,k,v,Probe.diff,add_comm] using h₁.mul hφ
    have hn : z ∉ tsupport φ.val := fun h' => h (φ.interior z h')
    have he : φ.val =ᶠ[nhds z] 0 := not_mem_tsupport_iff_eventuallyEq.mp hn
    have h0 : k z = 0 := by simp [k,Probe.diff,fderiv_of_not_mem_tsupport ℝ hn,he.eq_of_nhds]
    rw [h0]
    have hz : HasLineDerivAt ℝ (fun _ : Event => (0:ℝ)) 0 z v := hasDerivAt_const _ _
    exact hz.congr_of_eventuallyEq (he.mono fun y hy => by simp [p,hy])
  have h1 (z : Event) : HasLineDerivAt ℝ (fun _ : Event => (1:ℝ)) 0 z v := hasDerivAt_const _ _
  refine ⟨hi,?_⟩
  have result := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ:=μ) (B:=ContinuousLinearMap.mul ℝ ℝ) (by simp) (by simpa using hi)
    (by simpa using hp) h1 hg
  simpa [k] using result

theorem integrate (φ : Probe) (F R : Slot → Event → ℝ) (S : Event → ℝ)
    (hf : ∀ b, interiorCont (F b)) (hr : ∀ b, interiorCont (R b))
    (hd : ∀ b (z : Event), 0 < z.1 → HasLineDerivAt ℝ (F b) (R b z) z (direction4 b))
    (hs : ∀ z : Event, 0 < z.1 → (∑ b, R b z) = S z) :
    TestBalance μ F S φ := by
  let k := fun b z => F b z * φ.diff b z + R b z * φ.val z
  have he : (fun z => (∑ b, F b z * φ.diff b z) + S z * φ.val z) =
      fun z => ∑ b, k b z := by
    funext z
    simp only [k,sum_add_distrib,←sum_mul]
    by_cases h : 0 < z.1
    · rw [hs z h]
    have hn : z ∉ tsupport φ.val := fun h' => h (φ.interior z h')
    simp [(not_mem_tsupport_iff_eventuallyEq.mp hn).eq_of_nhds]
  have h (b : Slot) := integrate_slot μ φ b (F b) (R b) (hf b) (hr b) (hd b)
  have hi : ∀ b ∈ (univ : Finset Slot), Integrable (k b) μ := fun b _ => (h b).1
  unfold TestBalance
  rw [he]
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  exact sum_eq_zero fun b _ => (h b).2

end Kasumi.Continuum
#print axioms Kasumi.Continuum.diff_support
#print axioms Kasumi.Continuum.weighted
#print axioms Kasumi.Continuum.integrate_slot
#print axioms Kasumi.Continuum.integrate
