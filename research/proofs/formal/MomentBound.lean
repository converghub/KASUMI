import MomentCompress

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {g : ℝ → ℝ} {c q : ℝ}

theorem subinterval (h : AntitoneOn g (Icc a.lo a.hi)) (hf : Bent a g) (hc : a.lo<c)
    (hx : c≤x) (hy : x<y) (hz : y≤a.hi) :
    g x-g y ≤ (g a.lo-g a.hi)/(c-a.lo)*(y-x) := by
  have hu := hc.trans_le hx
  have hv := hf a.lo x y le_rfl hu hy hz
  have hl : Admits a x := ⟨hu.le,hy.le.trans hz⟩
  have hg : g y ≤ g x := h hl ⟨(hu.trans hy).le,hz⟩ hy.le
  have hh : g a.hi ≤ g x := h hl ⟨a.valid,le_rfl⟩ hl.2
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hc)]
  linarith only [hv,mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hg),
    mul_le_mul_of_nonneg_right hh (sub_pos.mpr hy).le]

theorem upper_slope (ha : a.lo<a.hi) (h : Profile a N D) (hq : q ∈ Ioo (0:ℝ) 1) :
    FiniteSlope a (compress a D q (N-1)) := by
  let g := D (N-1)
  let c := pull a q a.lo
  have hc : a.lo<c := pull_lo hq ha
  have hb : g a.hi ≤ g a.lo := h.anti ⟨le_rfl,ha.le⟩ ⟨ha.le,le_rfl⟩ ha.le
  have hu := sub_pos.mpr hq.2
  have hv := div_nonneg (sub_nonneg.mpr hb) (sub_pos.mpr hc).le
  refine ⟨(1-q)^(N-1)*((g a.lo-g a.hi)/(c-a.lo))*(1-q),
    mul_nonneg (mul_nonneg (by positivity) hv) hu.le,?_⟩
  intro x y hx hy hz
  have hm : c ≤ pull a q x := sub_nonneg.mp (by
    unfold c
    rw [pull_diff]
    exact mul_nonneg hu.le (sub_nonneg.mpr hx))
  have ht : pull a q y ≤ a.hi := (pulls hq (a:=a) ⟨hx.trans hy.le,hz⟩).2
  have hw := subinterval h.anti h.bent hc hm (pull_less hq a hy) ht
  rw [pull_diff] at hw
  change (1-q)^(N-1)*g (pull a q x)-(1-q)^(N-1)*g (pull a q y) ≤ _
  unfold g
  linarith only [mul_le_mul_of_nonneg_left hw (show 0≤(1-q)^(N-1) by positivity)]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.subinterval
#print axioms Kasumi.Buried.Moment.upper_slope
