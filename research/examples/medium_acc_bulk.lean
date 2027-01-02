import medium_acc_bulk_rates
import medium_acc_bulk_trace

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Reaction Wave Filter
open scoped Topology

/-- Pointwise Euler currents (including entropy) and the out-of-plane curl.
The two traces use distinct profiles at a moving front. -/
structure Bulk (K : ℝ) (R V : ℝ → ℝ) (F : Profile) (t x y z : ℝ) : Prop where
  balance : ∀ k : Law, ∃ a b c d : ℝ,
    HasDerivAt (fun s => amount k (stream K R V F s x y z)) a t ∧
    HasDerivAt (fun s => flux k 0 (stream K R V F t s y z)) b x ∧
    HasDerivAt (fun s => flux k 1 (stream K R V F t x s z)) c y ∧
    HasDerivAt (fun s => flux k 2 (stream K R V F t x y s)) d z ∧
    a+b+c+d = 0
  curl : vorticityZ (stream K R V F) t x y z =
    -4*t^2*R (x/t^2)*deriv (fun s => F (s,z)) (t^4*R (x/t^2)*(V (x/t^2)-2*(x/t^2)))

theorem bulk {K : ℝ} {R V : ℝ → ℝ} {F : Profile} {t x : ℝ}
    (hk : 0 < K) (hF : ContDiff ℝ 1 F) (ht : 0 < t) (h : LayerAt K R V (x/t^2))
    (y z : ℝ) : Bulk K R V F t x y z := by
  obtain ⟨_,_,_,_,_,he⟩ := similarity_rates hF ht h z
  have hp : 0 < densityField R t x := mul_pos (sq_pos_of_pos ht) h.1
  have ht' := he.densityT.continuousAt.eventually (lt_mem_nhds hp)
  have hx' := he.densityX.continuousAt.eventually (lt_mem_nhds hp)
  constructor
  · intro k
    obtain ⟨a,b,ha,hb,hab⟩ := currents he k
    refine ⟨a,b,0,0,ha.congr_of_eventuallyEq ?_,hb.congr_of_eventuallyEq ?_,
      hasDerivAt_const y (flux k 1 (stream K R V F t x y z)),?_,by simpa using hab⟩
    · filter_upwards [ht',lt_mem_nhds ht] with s hρ hs
      have hr : 0 < R (x/s^2) := pos_of_mul_pos_right hρ (sq_nonneg s)
      exact (stream_values hs hr hk (V (x/s^2)) (shearField R V F z s x) k).1
    · filter_upwards [hx'] with s hρ
      have hr : 0 < R (s/t^2) := pos_of_mul_pos_right hρ (sq_nonneg t)
      exact (stream_values ht hr hk (V (s/t^2)) (shearField R V F z t s) k).2.1
    · apply (hasDerivAt_const z (zCurrent k K (densityField R t x))).congr_of_eventuallyEq
      exact Eventually.of_forall fun s =>
        (stream_values ht h.1 hk (V (x/t^2)) (shearField R V F s t x) k).2.2.1
  · have hd : HasDerivAt (fun s => (stream K R V F t s y z).v 1)
        (-4*t^2*R (x/t^2)*deriv (fun s => F (s,z)) (labelField R V t x)) x := by
      apply he.tangentX.congr_of_eventuallyEq
      filter_upwards [hx'] with s hρ
      have hr : 0 < R (s/t^2) := pos_of_mul_pos_right hρ (sq_nonneg t)
      exact (stream_values ht hr hk (V (s/t^2)) (shearField R V F z t s) .mass).2.2.2
    have hy : HasDerivAt (fun s => (stream K R V F t x s z).v 0) 0 y :=
      hasDerivAt_const y ((stream K R V F t x y z).v 0)
    rw [vorticityZ,hd.deriv,hy.deriv,sub_zero]
    rfl

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.bulk
