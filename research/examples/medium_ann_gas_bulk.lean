import medium_ann_gas_rates

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Wave Filter
open Driven (gasState densityField axialField stream_values)
open scoped Topology

/-- The radius multiplies the time density and the radial and axial
currents. The azimuthal derivative acts on the unweighted current.
The source on the radial momentum row is the hoop pressure. -/
structure Bulk (K : ℝ) (R V : ℝ → ℝ) (F : Profile) (t r θ z : ℝ) : Prop where
  balance : ∀ k : Law, ∃ a b : ℝ,
    HasDerivAt (fun s => r * amount k (tube K R V F s r θ z)) a t ∧
    HasDerivAt (fun s => s * flux k 0 (tube K R V F t s θ z)) b r ∧
    HasDerivAt (fun s => r * flux k 1 (tube K R V F t r θ s)) 0 z ∧
    HasDerivAt (fun s => flux k 2 (tube K R V F t r s z)) 0 θ ∧
    a+b = hoop k K (densityField R t r)
  curl : deriv (fun s => (tube K R V F t s θ z).v 1) r =
    -6*t^4*(r/t^2)*R (r/t^2)*deriv (fun s => F (s,θ))
      (t^6*(r/t^2)*R (r/t^2)*(V (r/t^2)-2*(r/t^2)))

theorem bulk {K : ℝ} {R V : ℝ → ℝ} {F : Profile} {t r : ℝ}
    (hk : 0 < K) (hf : ContDiff ℝ 1 F) (ht : 0 < t) (h : Layer K R V (r/t^2))
    (θ z : ℝ) : Bulk K R V F t r θ z := by
  obtain ⟨_,_,_,_,_,he⟩ := ring_rates hf ht h θ
  have hp : 0 < densityField R t r := mul_pos (sq_pos_of_pos ht) h.2.1
  have ht' := he.densityT.continuousAt.eventually (lt_mem_nhds hp)
  have hr' := he.densityX.continuousAt.eventually (lt_mem_nhds hp)
  constructor
  · intro k
    obtain ⟨a,b,ha,hb,hab⟩ := tube_currents he k
    have hA := ha.const_mul r
    have hB := (hasDerivAt_id' r).mul hb
    refine ⟨_,_,hA.congr_of_eventuallyEq ?_,hB.congr_of_eventuallyEq ?_,
      hasDerivAt_const z (r*flux k 1 (tube K R V F t r θ z)),?_,?_⟩
    · filter_upwards [ht',lt_mem_nhds ht] with s hρ hs
      have hr : 0 < R (r/s^2) := pos_of_mul_pos_right hρ (sq_nonneg s)
      exact congrArg (r * ·) (stream_values hs hr hk (V (r/s^2)) (driftField R V F θ s r) k).1
    · filter_upwards [hr'] with s hρ
      have hr : 0 < R (s/t^2) := pos_of_mul_pos_right hρ (sq_nonneg t)
      exact congrArg (s * ·) (stream_values ht hr hk (V (s/t^2)) (driftField R V F θ t s) k).2.1
    · apply (hasDerivAt_const θ (Driven.zCurrent k K (densityField R t r))).congr_of_eventuallyEq
      exact Eventually.of_forall fun s =>
        (stream_values ht h.2.1 hk (V (r/t^2)) (driftField R V F s t r) k).2.2.1
    · linear_combination hab
  · have hd : HasDerivAt (fun s => (tube K R V F t s θ z).v 1)
        (-6*t^4*(r/t^2)*R (r/t^2)*deriv (fun s => F (s,θ)) (ringLabel R V t r)) r := by
      apply he.tangentX.congr_of_eventuallyEq
      filter_upwards [hr'] with s hρ
      have hr : 0 < R (s/t^2) := pos_of_mul_pos_right hρ (sq_nonneg t)
      exact (stream_values ht hr hk (V (s/t^2)) (driftField R V F θ t s) .mass).2.2.2
    exact hd.deriv

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.bulk
