import ImpactSecondTerms

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! Each of the four tested volume contributions is integrable
separately. The six terms of the entropy budget are ordered as in
the heating ledger, with Fourier conduction in the last place. -/

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)
  (c : Fin 4) {ψ : Scalar} (φ : Bool → Scalar)

def amount (ψ : Scalar) := ∫ z in w.box, ψ z * term d b S c z

def component := 2 * both fun j => amount d w j c (φ j)

def entries : Fin 6 → ℝ :=
  ![totalFront w φ,component d w 0 φ,component d w 1 φ,component d w 3 φ,
    totalJoint d w φ,component d w 2 φ]

theorem box_ae : ∀ᵐ z ∂volume.restrict w.box, z ∈ w.box :=
  ae_restrict_mem (by rw [w.box_eq]; exact measurableSet_Icc)

variable (ho : S.Oriented) (hn : Nonexpanding S) (ht : d.start ≤ w.start)
include ho ht

theorem term_ae (hψ : ∀ z, 0 ≤ ψ z) :
    0 ≤ᵐ[volume.restrict w.box] (fun z => ψ z * term d b S c z) := by
  filter_upwards [box_ae w] with z hz
  exact mul_nonneg (hψ z) (term_nonneg d b S ho c z (ht.trans hz.1.1) hz.2.2.1)

theorem amount_nonneg (hψ : ∀ z, 0 ≤ ψ z) : 0 ≤ amount d w b c ψ :=
  integral_nonneg_of_ae (term_ae d w b c ho ht hψ)

theorem component_nonneg (hφ : ∀ j z, 0 ≤ φ j z) : 0 ≤ component d w c φ :=
  mul_nonneg zero_le_two (add_nonneg (amount_nonneg d w false c ho ht (hφ false))
    (amount_nonneg d w true c ho ht (hφ true)))

include hn

theorem term_integrable (hp : ContDiff ℝ 1 ψ) :
    IntegrableOn (fun z => ψ z * term d b S c z) w.box volume := by
  have h := (integrable d w b false ho hn ht (φ := 1) contDiff_const).2
  simp only [Pi.one_apply,one_mul] at h
  have hi : IntegrableOn (term d b S c) w.box volume := by
    refine Integrable.mono' h (term_measurable d b S c).aestronglyMeasurable ?_
    filter_upwards [box_ae w] with z hz
    have he (k : Fin 4) := term_nonneg d b S ho k z (ht.trans hz.1.1) hz.2.2.1
    rw [Real.norm_eq_abs,abs_of_nonneg (he c),←decompose d b w false z hz.2.2.1]
    exact Finset.single_le_sum (f := fun k => term d b S k z) (fun k _ => he k)
      (Finset.mem_univ c)
  exact IntegrableOn.continuousOn_mul hp.continuous.continuousOn hi
    (by rw [w.box_eq]; exact isCompact_Icc)

theorem volume_split (hp : ContDiff ℝ 1 ψ) :
    volumeSource d w b i ψ = amount d w b 0 ψ + amount d w b 1 ψ +
      amount d w b 2 ψ + amount d w b 3 ψ := by
  have e : (fun z => ψ z * rate d w b i z) =ᵐ[volume.restrict w.box]
      (fun z => ∑ k : Fin 4, ψ z * term d b S k z) := by
    filter_upwards [box_ae w] with z hz
    rw [←decompose d b w i z hz.2.2.1,Finset.mul_sum]
  rw [volumeSource,integral_congr_ae e,integral_finset_sum _
    (fun k _ => term_integrable d w b k ho hn ht hp),Fin.sum_univ_four]
  rfl

theorem sum_entries (hp : ∀ j, ContDiff ℝ 1 (φ j)) :
    (∑ k, entries d w φ k) = generated d w φ := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_five,entries,generated,totalVolume,four,both,
    fun j k => volume_split d w j k ho hn ht (hp j)]
  change totalFront w φ + (component d w 0 φ + component d w 1 φ +
    component d w 3 φ + totalJoint d w φ + component d w 2 φ) = _
  unfold component both
  ring

theorem entries_nonneg (hc : Joined φ) (hφ : ∀ j z, 0 ≤ φ j z) :
    ∀ k, 0 ≤ entries d w φ k := by
  obtain ⟨_,hf,hj⟩ := nonnegative d w φ ho hn ht hc hφ
  intro k
  fin_cases k
  · exact hf
  · exact component_nonneg d w _ φ ho ht hφ
  · exact component_nonneg d w _ φ ho ht hφ
  · exact component_nonneg d w _ φ ho ht hφ
  · exact hj
  exact component_nonneg d w _ φ ho ht hφ

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.box_ae
#print axioms Kasumi.Impact.Film.Second.term_ae
#print axioms Kasumi.Impact.Film.Second.amount_nonneg
#print axioms Kasumi.Impact.Film.Second.component_nonneg
#print axioms Kasumi.Impact.Film.Second.term_integrable
#print axioms Kasumi.Impact.Film.Second.volume_split
#print axioms Kasumi.Impact.Film.Second.sum_entries
#print axioms Kasumi.Impact.Film.Second.entries_nonneg
