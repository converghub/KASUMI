import medium_fb_shell_base
import medium_ann_axial_motion

/-! Axial shear on a radially moving cylindrical wall. Only the material
shift and its stored energy use the translated clock. Spatial tractions
use the actual radius √(q + 2y) at the current instant. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Set Filter
open scoped Topology

def sleeveSpeed (d : LoadModel) (β s t : ℝ) := β*s*t/(d.ρs*d.A)

def sleeveShift (d : LoadModel) (β s t y : ℝ) :=
  axialShift d.b (t+1) d.L d.A d.ρs d.G (β*s) y

def sleeveStorage (d : LoadModel) (β s t y : ℝ) :=
  axialStorage d.b (t+1) d.L d.A d.ρs d.G (β*s) y

def sleeveShear (d : LoadModel) (q β s t y : ℝ) :=
  d.G*(d.b^2+2*y)*deriv (sleeveShift d β s t) y / Real.sqrt (q+2*y)

structure SleevePoint (d : LoadModel) (q β s t y : ℝ) : Prop where
  motion : HasDerivAt (fun u => sleeveShift d β s u y) (sleeveSpeed d β s t) t
  gradient : HasDerivAt (sleeveShift d β s t)
    (β*s/(d.G*d.A)*(y-d.L)/(d.b^2+2*y)) y
  stationary : HasDerivAt (fun u => sleeveStorage d β s u y) 0 t
  momentum : HasDerivAt (fun v => Real.sqrt (q+2*v)*sleeveShear d q β s t v)
    (d.ρs*deriv (sleeveSpeed d β s) t) y
  work : HasDerivAt
    (fun v => Real.sqrt (q+2*v)*sleeveShear d q β s t v*sleeveSpeed d β s t)
    (deriv (fun u => d.ρs*(sleeveSpeed d β s u)^2/2+sleeveStorage d β s u y) t) y

structure SleeveLaws (d : LoadModel) (q β s t : ℝ) : Prop where
  rest : sleeveSpeed d β s 0 = 0
  acceleration : HasDerivAt (sleeveSpeed d β s) (β*s/(d.ρs*d.A)) t
  solid : ∀ y ∈ Icc d.L (d.L+d.A), SleevePoint d q β s t y
  bond : sleeveShear d q β s t d.L = 0
  traction : Real.sqrt (q+2*(d.L+d.A))*sleeveShear d q β s t (d.L+d.A) = β*s
  power : deriv (fun u => d.ρs*d.A*(sleeveSpeed d β s u)^2/2) t + β*s^2 =
    β*s*(sleeveSpeed d β s t+s)

theorem sleeve_accel (d : LoadModel) (β s t : ℝ) :
    HasDerivAt (sleeveSpeed d β s) (β*s/(d.ρs*d.A)) t := by
  exact (((hasDerivAt_id' t).const_mul (β*s)).div_const (d.ρs*d.A)).congr_deriv (by ring)

theorem sleeve_power {d : LoadModel} (hd : ShellPositive d) (β s t : ℝ) :
    HasDerivAt (fun v => d.ρs*d.A*(sleeveSpeed d β s v)^2/2)
      (β*s*(sleeveSpeed d β s t+s)-β*s^2) t := by
  have hρ := hd.hs
  have hA := hd.hA
  refine ((((sleeve_accel d β s t).pow 2).const_mul (d.ρs*d.A)).div_const 2).congr_deriv ?_
  norm_num
  field_simp
  ring

theorem sleeve_traction {d : LoadModel} {q y : ℝ} (hd : ShellPositive d)
    (hb : 0 < d.b) (hq : 0 < q) (hy : 0 ≤ y) (β s t : ℝ) :
    Real.sqrt (q+2*y)*sleeveShear d q β s t y = β*s/d.A*(y-d.L) := by
  have hg : HasDerivAt (sleeveShift d β s t) (β*s/(d.G*d.A)*(y-d.L)/(d.b^2+2*y)) y :=
    axial_gradient hb hd.hL hd.hA hd.hG hy (t+1) d.ρs (β*s)
  rw [sleeveShear,hg.deriv]
  have hG := hd.hG
  have hA := hd.hA
  have hp : 0 < d.b^2+2*y := by positivity
  have hr : 0 < Real.sqrt (q+2*y) := by positivity
  field_simp
  ring

theorem sleeve_point {d : LoadModel} {q y : ℝ} (hd : ShellPositive d)
    (hb : 0 < d.b) (hq : 0 < q) (hy : d.L ≤ y) (β s t : ℝ) :
    SleevePoint d q β s t y := by
  have hp := hd.hL.trans_le hy
  have hu := sleeve_accel d β s t
  have hs : HasDerivAt (fun u => sleeveStorage d β s u y) 0 t := by
    have h := axial_stationary hb hd.hL hd.hA hd.hG hp.le (t+1) d.ρs (β*s)
    exact (h.comp t ((hasDerivAt_id' t).add_const 1)).congr_deriv (zero_mul _)
  have hm : HasDerivAt (fun v => Real.sqrt (q+2*v)*sleeveShear d q β s t v)
      (d.ρs*deriv (sleeveSpeed d β s) t) y := by
    rw [hu.deriv]
    refine ((((hasDerivAt_id' y).sub_const d.L).const_mul (β*s/d.A)).congr_deriv
      ?_).congr_of_eventuallyEq ?_
    · have hρ := hd.hs
      have hA := hd.hA
      field_simp
      ring
    · filter_upwards [Ioi_mem_nhds hp] with v hv
      exact sleeve_traction hd hb hq (le_of_lt hv) β s t
  refine ⟨?_,axial_gradient hb hd.hL hd.hA hd.hG hp.le (t+1) d.ρs (β*s),hs,hm,?_⟩
  · have hf := axial_time d.b (t+1) d.L d.A d.ρs d.G (β*s) y
    refine (hf.comp t ((hasDerivAt_id' t).add_const 1)).congr_deriv ?_
    unfold axialSpeed sleeveSpeed
    ring
  · refine (hm.mul_const (sleeveSpeed d β s t)).congr_deriv ?_
    have hk := ((((hu.pow 2).const_mul d.ρs).div_const 2).add hs).deriv
    rw [hk,hu.deriv]
    norm_num
    ring

theorem sleeve_laws {d : LoadModel} {q : ℝ} (hd : ShellPositive d) (hb : 0 < d.b)
    (hq : 0 < q) (β s t : ℝ) : SleeveLaws d q β s t := by
  have hL := hd.hL
  have hA := hd.hA
  refine ⟨by simp [sleeveSpeed],sleeve_accel d β s t,
    fun _ hy => sleeve_point hd hb hq hy.1 β s t,?_,?_,?_⟩
  · have he := sleeve_traction hd hb hq hL.le β s t
    rw [sub_self,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  · rw [sleeve_traction hd hb hq (by positivity)]
    field_simp
  · rw [(sleeve_power hd β s t).deriv,sub_add_cancel]

end Kasumi.FreeBoundary.Medium.Annulus

#print axioms Kasumi.FreeBoundary.Medium.Annulus.sleeve_accel
#print axioms Kasumi.FreeBoundary.Medium.Annulus.sleeve_power
#print axioms Kasumi.FreeBoundary.Medium.Annulus.sleeve_traction
#print axioms Kasumi.FreeBoundary.Medium.Annulus.sleeve_point
#print axioms Kasumi.FreeBoundary.Medium.Annulus.sleeve_laws
