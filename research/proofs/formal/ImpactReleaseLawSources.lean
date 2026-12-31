import ImpactReleaseLawBudget
import ImpactReleaseLawTerms

/-! Six tested contributions, in the order of the heating ledger
followed by conduction. Each bulk density is separately integrable
by domination by the total local entropy production. -/
noncomputable section
namespace Kasumi.Impact.Film.Release.Second
open Coupled Wedge MeasureTheory
open Kasumi.Impact.Film.Second (totalFront fronts_nonneg box_ae)

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)
  (c : Fin 4) {ψ : Scalar} (φ : Bool → Scalar)

def amount (ψ : Scalar) := ∫ z in w.box, ψ z * term d b S c z

def component := 2 * both fun j => amount d w j c (φ j)

def entries : Fin 6 → ℝ :=
  ![totalFront w φ,component d w 0 φ,component d w 1 φ,component d w 3 φ,
    totalJoint d w φ,component d w 2 φ]

variable (ho : S.Oriented) (hn : Expanding S) (ht : d.start ≤ w.start)
include ho hn ht

theorem term_ae (hψ : ∀ z, 0 ≤ ψ z) :
    0 ≤ᵐ[MeasureTheory.volume.restrict w.box] (fun z => ψ z * term d b S c z) := by
  filter_upwards [box_ae w] with z hz
  exact mul_nonneg (hψ z) (term_nonneg d b w ho hn ht c hz)

theorem amount_nonneg (hψ : ∀ z, 0 ≤ ψ z) : 0 ≤ amount d w b c ψ :=
  integral_nonneg_of_ae (term_ae d w b c ho hn ht hψ)

theorem component_nonneg (hφ : ∀ j z, 0 ≤ φ j z) : 0 ≤ component d w c φ :=
  mul_nonneg zero_le_two (add_nonneg (amount_nonneg d w false c ho hn ht (hφ false))
    (amount_nonneg d w true c ho hn ht (hφ true)))

theorem term_integrable (hp : ContDiff ℝ 1 ψ) :
    IntegrableOn (fun z => ψ z * term d b S c z) w.box MeasureTheory.volume := by
  have h := (integrable d w b false ho hn ht (φ := 1) contDiff_const).2
  simp only [Pi.one_apply,one_mul] at h
  have hi : IntegrableOn (term d b S c) w.box MeasureTheory.volume := by
    refine Integrable.mono' h (term_measurable d b S c).aestronglyMeasurable ?_
    filter_upwards [box_ae w] with z hz
    have he (k : Fin 4) := term_nonneg d b w ho hn ht k hz
    rw [Real.norm_eq_abs,abs_of_nonneg (he c),←decompose d b w false hn hz]
    exact Finset.single_le_sum (f := fun k => term d b S k z) (fun k _ => he k)
      (Finset.mem_univ c)
  exact IntegrableOn.continuousOn_mul hp.continuous.continuousOn hi
    (by rw [w.box_eq]; exact isCompact_Icc)

theorem volume_split (hp : ContDiff ℝ 1 ψ) :
    volumeSource d w b i ψ = amount d w b 0 ψ + amount d w b 1 ψ +
      amount d w b 2 ψ + amount d w b 3 ψ := by
  have e : (fun z => ψ z * rate d w b i z) =ᵐ[MeasureTheory.volume.restrict w.box]
      (fun z => ∑ k : Fin 4, ψ z * term d b S k z) := by
    filter_upwards [box_ae w] with z hz
    rw [←decompose d b w i hn hz,Finset.mul_sum]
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
  intro k
  fin_cases k
  · exact mul_nonneg zero_le_two
      (add_nonneg (fronts_nonneg w false (hφ false)) (fronts_nonneg w true (hφ true)))
  · exact component_nonneg d w _ φ ho hn ht hφ
  · exact component_nonneg d w _ φ ho hn ht hφ
  · exact component_nonneg d w _ φ ho hn ht hφ
  · exact add_nonneg (interface_nonneg d w false φ ho hn hc hφ)
      (interface_nonneg d w true φ ho hn hc hφ)
  exact component_nonneg d w _ φ ho hn ht hφ

end Kasumi.Impact.Film.Release.Second
#print axioms Kasumi.Impact.Film.Release.Second.term_ae
#print axioms Kasumi.Impact.Film.Release.Second.amount_nonneg
#print axioms Kasumi.Impact.Film.Release.Second.component_nonneg
#print axioms Kasumi.Impact.Film.Release.Second.term_integrable
#print axioms Kasumi.Impact.Film.Release.Second.volume_split
#print axioms Kasumi.Impact.Film.Release.Second.sum_entries
#print axioms Kasumi.Impact.Film.Release.Second.entries_nonneg
