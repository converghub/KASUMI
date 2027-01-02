import medium_ann_ledger
import medium_ann_tail

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Driven Wave

def storedTotal (M b t : ℝ) (R V : ℝ → ℝ) (F : Profile) (L A ρl ρs G β s θ z : ℝ) :=
  (∫ x in (front M*t^2)..(b*t^2), x * amount .energy (tube (tailK M) R V F t x θ z)) +
    radialEnergy b t L A ρl ρs G + ρs*A*(axialSpeed t A ρs (β*s))^2/2

variable {M b t L A ρl ρs α μ G η β s : ℝ} {R V : ℝ → ℝ} {F : Profile}

/-- Energy includes the gas internal energy and all axial gas motion.
The constant solid pre-shear energy can be dropped. -/
theorem total_rate (hM : 1 < M) (hb : 0 < b) (ht : 0 < t) (hL : 0 < L) (hA : 0 < A)
    (h : RingResolved M b R V) (hg : GasBudget M b R V) (ha : AxialLaws b t L A ρs G β s)
    (hF : Continuous F) (ρl α μ η θ z : ℝ) :
    HasDerivAt (fun u => storedTotal M b u R V F L A ρl ρs G β s θ z)
      (front M*t^2*movingFlux .energy (2*front M*t)
        (preShock M (front M) t (F (t^6*front M*M,θ))) +
       outerPower b t (wallP M b R) L A ρl ρs α μ G η β s -
       recoveredWork (rate b t) (face b t) (radius b t L) (radius b t (L+A)) ⟨α,μ,η,β⟩ -
       β*s^2) t := by
  have he := moving_energy hM h.width h.eqs h.sub h.density h.velocity h.wall hg hF ht θ z
  have hr := radial_total_budget hb ht hL hA (wallP M b R) ρl ρs α μ G η
  have hh := ((ha.acceleration.pow 2).const_mul (ρs*A)).div_const 2
  have hx := hh.congr_deriv (hh.deriv.symm.trans (eq_sub_of_add_eq ha.power))
  refine ((he.add hr).add hx).congr_deriv ?_
  simp only [outerPower,wallP,rate,recoveredWork]
  ring

structure Balance (M b t : ℝ) (R V : ℝ → ℝ) (L A ρl ρs α μ G η β s : ℝ) : Prop where
  positive : ∀ i, 0 < irreversible M b t L A α μ η β s i
  split : HasDerivAt (fun u => ringMechanical M b u R V L A ρl ρs G β s)
      (provided M b t R L A ρl ρs α μ G η β s - reversibleRate M b t R V -
        ∑ i, irreversible M b t L A α μ η β s i) t
  total : ∀ (F : Profile), Continuous F → ∀ θ z,
    HasDerivAt (fun u => storedTotal M b u R V F L A ρl ρs G β s θ z)
      (front M*t^2*movingFlux .energy (2*front M*t)
        (preShock M (front M) t (F (t^6*front M*M,θ))) +
       outerPower b t (wallP M b R) L A ρl ρs α μ G η β s -
       recoveredWork (rate b t) (face b t) (radius b t L) (radius b t (L+A)) ⟨α,μ,η,β⟩ -
       β*s^2) t
  error : ∀ ε p, TapNoise ε p (observe b t (wallP M b R) L A ρl ρs α μ G η β s) →
    ε < p.slip →
    |deriv (fun u => ringMechanical M b u R V L A ρl ρs G β s) t +
      reversibleRate M b t R V + inferred M b t L A ρl ρs G p -
      provided M b t R L A ρl ρs α μ G η β s| ≤
      2*ε*rate b t + ε*(|p.force|+|p.slip|+ε)

theorem balance (hM : 1 < M) (hb : 0 < b) (ht : 0 < t) (hL : 0 < L) (hA : 0 < A)
    (h : RingResolved M b R V) (hg : GasBudget M b R V) (ha : AxialLaws b t L A ρs G β s)
    (hi : Identified b t (wallP M b R) L A ρl ρs α μ G η β s)
    (hα : 0 < α) (hμ : 0 < μ) (hη : 0 < η) (hβ : 0 < β) (hs : 0 < s) :
    Balance M b t R V L A ρl ρs α μ G η β s := by
  have he := mechanical_rate hb ht hL hA hg ha ρl α μ η
  refine ⟨positive_five hM hb ht hL hA hα hμ hη hβ hs,he,
    fun _ hF => total_rate hM hb ht hL hA h hg ha hF ρl α μ η,?_⟩
  intro ε p hn hs'
  have hc := (hi.stable ε p hn hs').2.total (front M*t^7*Reaction.heat (incident M))
  rw [he.deriv,total_five]
  unfold inferred
  convert hc using 2
  ring

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.total_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.balance
