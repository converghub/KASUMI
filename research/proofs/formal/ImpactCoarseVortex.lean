import ImpactCoarseSecant
import ImpactRealize

/-! A fourth-order local remainder after subtracting the normal
jump and the leading vorticity term. The reference curl is the
upstream trace of the actual incoming gas at the wave. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory

def curlSquare (g : ℝ → ℝ) (y : ℝ) := (deriv g y)^2

def CurlSlope (g : ℝ → ℝ) (s : Set ℝ) (K : ℝ) :=
  0 ≤ K ∧ ∀ u ∈ s, ∀ v ∈ s, |curlSquare g u - curlSquare g v| ≤ K*|u-v|

theorem curl_slope {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a b : ℝ) :
    ∃ K : ℝ, CurlSlope g (Set.Icc a b) K := by
  have hd : ContDiff ℝ 1 (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2
  have hc : ContDiff ℝ 1 (curlSquare g) := hd.pow 2
  obtain ⟨L,hL⟩ := (show IsCompact (Set.Icc a b) from isCompact_Icc).exists_bound_of_continuousOn
    (hc.continuous_deriv le_rfl).continuousOn
  refine ⟨max 0 L,le_max_left _ _,?_⟩
  intro u hu v hv
  have he := (convex_Icc (𝕜 := ℝ) _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hc.differentiable le_rfl z)
    (fun z hz => (hL z hz).trans (le_max_right 0 L)) hv hu
  simpa only [Real.norm_eq_abs] using he

theorem upstream_curl (S : Stack) (z : X) :
    Pulse.curl₂ S.air z = -deriv S.f (z 1) := by
  rw [signal_up,Pulse.curl₂,Pulse.curl
    (Pulse.branch_layer S.gas.a (Pulse.carried S.f S.smooth_f 1 0 0)),
    Pulse.pulse_omega S.f S.smooth_f]
  simp

def incomingCurl (S : Stack) (t : ℝ) := Pulse.curl₂ S.air ![t,S.gas.s*t,0,0]

theorem incoming_square (S : Stack) (t : ℝ) :
    (incomingCurl S t)^2 = curlSquare S.f (S.gas.s*t) := by
  rw [incomingCurl,upstream_curl,neg_sq]
  rfl

variable {S : Stack} {l r t K : ℝ} {w : Window S} {B : Base} {f : Frame}

theorem local_curl (hk : CurlSlope S.f (labelRange w t) K)
    (hw : w.left ≤ l) (hl : l ≤ S.gas.s*t) (hr : S.gas.s*t ≤ r) (he : r ≤ 0) :
    let d := transported S.gas t r - transported S.gas t l
    ∀ y ∈ Set.Icc (transported S.gas t l) (transported S.gas t r),
      (deriv S.f y)^2 ∈ Set.Icc ((incomingCurl S t)^2 - K*d) ((incomingCurl S t)^2 + K*d) := by
  intro d y hy
  have ha := (transport_order S.gas t hw).1
  have hb := (transport_order S.gas t he).1
  have hx := (transport_order S.gas t hl).1
  have hz := (transport_order S.gas t hr).1
  rw [label_right (I := S.gas) (t := t) le_rfl] at hx hz
  have hy' : y ∈ labelRange w t := ⟨ha.trans hy.1,hy.2.trans hb⟩
  have hx' : S.gas.s*t ∈ labelRange w t := ⟨ha.trans hx,hz.trans hb⟩
  have hu : |y - S.gas.s*t| ≤ d := by
    unfold d
    rw [abs_le]
    constructor <;> linarith only [hy.1,hy.2,hx,hz]
  have hv := abs_le.mp ((hk.2 _ hy' _ hx').trans (mul_le_mul_of_nonneg_left hu hk.1))
  rw [incoming_square]
  change curlSquare S.f y ∈ _
  constructor <;> linarith only [hv.1,hv.2]

theorem vortex_remainder (h : gasCell f B S.gas S.f t l r)
    (hk : CurlSlope S.f (labelRange w t) K) (hw : w.left ≤ l) (hl : l ≤ S.gas.s*t)
    (hr : S.gas.s*t ≤ r) (he : r ≤ 0) :
    let d := transported S.gas t r - transported S.gas t l
    |variance f (box B l r) 2 - S.gas.a.ρ * area B * (incomingCurl S t)^2 * d^3 / 24| ≤
      S.gas.a.ρ * area B * K * d^4 / 24 := by
  intro d
  have hu := gas_shear_bounds (hl.trans hr) h (S.smooth_f.differentiable (by norm_num))
    (local_curl hk hw hl hr he)
  rw [abs_le]
  unfold d
  constructor <;> linarith only [hu.1,hu.2]

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.curl_slope
#print axioms Kasumi.Impact.Coarse.upstream_curl
#print axioms Kasumi.Impact.Coarse.incoming_square
#print axioms Kasumi.Impact.Coarse.local_curl
#print axioms Kasumi.Impact.Coarse.vortex_remainder
