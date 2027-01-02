import medium_swell_motion
import medium_wave
import medium_gain

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

/-- The gas problem is posed at a *fixed* reading of the material port.
Its time coordinate is independent of the material time of the reading. -/
def closing (M : ℝ) (v : Ocean) := incident M - swellRead v

theorem front_at_reading {M : ℝ} {v : Ocean} (h : 0 < closing M v)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    Wave.Transmission (incident M) (closing M v) h F ∧
    (swell M).inlet.shock v = Reaction.heat (closing M v) ∧
    (swell M).inlet.rev v = Sweep.reversible (closing M v) ∧
    (swell M).inlet.load v = Reaction.push (closing M v) • gram swellL lake swellMode := by
  refine ⟨Wave.transmission _ h hF,swell_shock _ _,?_⟩
  simp only [swell,weighted,swellBase,massPort,pulse,Port.load,Port.rev,integral_dirac,
    inner_zero_right,add_zero,closing,swellRead,and_self]

theorem measured_heat {M : ℝ} {v : Ocean} (h : 0 < closing M v)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (t y z : ℝ) :
    let r := closing M v
    let X := (incident M - Reaction.mach r)*t
    let A := Wave.vorticityZ (Wave.incidentField (incident M) r F) t X y z
    let B := Wave.vorticityZ (Wave.transmittedField (incident M) r h F) t X y z
    A ≠ 0 → B/A ∈ Icc (199/100) (201/100) →
      Reaction.mach r ∈ Icc (19850/10000) (20151/10000) ∧
      (swell M).inlet.shock v ∈ Icc (4791/10000) (5217/10000) := by
  intro r X A B hn hg
  rw [show B/A = Wave.compression r from Wave.gain_ratio _ h hF _ _ _ hn] at hg
  rw [(front_at_reading h hF).2.1]
  exact Wave.gain_interval h hg

theorem closing_square {r : ℝ} (hr : 0 < r) :
    r^2 = 2*(Wave.compression r - 1)^2/(Wave.compression r*(3-Wave.compression r)) := by
  obtain ⟨hm,hp,_,_⟩ := Wave.gain_inverse hr
  have h := congrArg (fun u : ℝ => u^2) hp
  simp only [Reaction.push,max_eq_left hr.le,mul_pow,hm] at h
  obtain ⟨hl,hu⟩ := Wave.compression_range hr
  have ha := one_pos.trans hl
  have hb := sub_pos.mpr hu
  field_simp at h ⊢
  apply mul_right_cancel₀ hb.ne'
  linarith only [h]

/-- A time sequence of spatially uniform downstream states with this
normal speed and y-independent shear would require a zero density rate
in the bulk. This condition fails already at launch. -/
theorem changing_density {M : ℝ} (hM : 1 < M) {x : ℝ → State Ocean}
    (hx : ∀ t : ℝ, 0 ≤ t → OrdinaryMotion (swell M) 0 0 t x) :
    ¬ HasDerivAt (fun t => Wave.compression (closing M (x t).2.1)) 0 0 := by
  let r := fun t => closing M (x t).2.1
  let C := fun t => Wave.compression (r t)
  have h0 : 0 < r 0 := by simpa [r,closing,swellRead,(hx 0 le_rfl).1,start] using (prescribed hM).1
  have ht := (innerSL ℝ (gram swellL lake swellMode)).hasFDerivAt.comp_hasDerivAt 0
    (swell_acceleration hx)
  have hd : HasDerivAt r (-(Reaction.push (incident M) * swellRead swellMode)) 0 :=
    (ht.const_sub (incident M)).congr_deriv (by simp [real_inner_smul_right,swellRead])
  intro h
  have hc : HasDerivAt C 0 0 := h
  obtain ⟨hl,hu⟩ := Wave.compression_range h0
  have hn : C 0 * (3-C 0) ≠ 0 := (mul_pos (one_pos.trans hl) (sub_pos.mpr hu)).ne'
  have hj := (((hc.sub_const 1).pow 2).const_mul 2).div (hc.mul (hc.const_sub 3)) hn
  have he : HasDerivAt (fun s => (r s)^2) 0 0 := by
    refine (hj.congr_deriv (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h0)] with s hs using closing_square hs
  have hy := (hd.pow 2).unique he
  norm_num at hy
  exact swell_direction.ne' ((hy.resolve_left h0.ne').resolve_left (prescribed hM).2.2.ne')

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.front_at_reading
#print axioms Kasumi.FreeBoundary.Medium.measured_heat
#print axioms Kasumi.FreeBoundary.Medium.closing_square
#print axioms Kasumi.FreeBoundary.Medium.changing_density
