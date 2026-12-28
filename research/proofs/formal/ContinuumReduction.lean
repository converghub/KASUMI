import ContinuumVortex
import SlipClockBounds
import ContinuumSelectUnique

/-! Reverse the reduction using the actual gas momentum equation.
No differentiability or differential equation for w is an input. -/
noncomputable section
namespace Kasumi.Continuum
open Finset EulerRay SlipClock Set

theorem necessary {g : Medium} (hc : ∀ i, (g i).cv = 1) {M : ℝ}
    {K : Closure} {w : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hw : 0 < w t) (hb : w t ≤ d t)
    {r : Slot → D → Rates D} (h : Balance g K (solution g M w) t 0 r) :
    HasDerivAt w (-(K (d t) (w t))*w t) t := by
  let B := vortex (M*sound g-1)
  have hs := shear (M*sound g-1)
  have hp := thermal_pos (d_pos t) (d_le t ht) hw hb
  have hr (b : D) : (r (some b) 0).dp 0 =
      (jet g direction (B 0) (gradient 0) (d t) (w t) (K (d t) (w t)) (some b) 0).dp 0 := by
    have hs' := space_line direction_unit (g 0) 0 b (thermal (d t) (w t) 0)
      ((hs.line 0 b).add_const (side 0*w t))
    simp only [Function.update_eq_self] at hs'
    exact ((h.derivatives (some b) 0).mom_eq 0).unique (hs'.mom_eq 0)
  have hx : (∑ b, (r (some b) 0).dp 0) = 0 := by
    simp_rw [hr]
    exact (transport_zero g direction (B 0) (gradient 0) _ _ _ (hs.flat 0) 0).2.1 0
  have hd := h.conservative.mom_eq 0 0
  rw [Fintype.sum_option,hx,add_zero] at hd
  change (r none 0).dp 0 = -PhaseDrag.force (vel (packet g direction (B 0) (d t) (w t)))
    (dragLaw g K (packet g direction (B 0) (d t) (w t))) 0 0 at hd
  rw [read_law direction_unit hc K _ _ _ hw hp,traction] at hd
  have hu := (h.derivatives none 0).mom_eq 0
  rw [hd] at hu
  have hz : HasDerivAt (fun s => 1/3*(B 0+w s)) (-(1/3*(K (d t) (w t)*w t))) t := by
    simpa [axis,time,coord,restrict,mom,mass,NormalTrace.j,NormalTrace.u,solution,
      flow,packet,state,massOf,side,Fin.ext_iff,direction,B,div_eq_mul_inv] using hu
  convert (hz.const_mul 3).sub_const (B 0) using 1
  · funext s; ring
  ring

/-- Exact PDE criterion within the shear family. -/
theorem criterion {g : Medium} (hc : ∀ i, (g i).cv = 1) (M : ℝ) {K : Closure}
    (hk : ∀ x y, 1 ≤ K x y) (w : ℝ → ℝ) (h₀ : w 0 = 1)
    (hw : ∀ t, 0 ≤ t → 0 < w t) (hb : ∀ t, 0 ≤ t → w t ≤ d t) :
    Solves g K (solution g M w) ↔ Mode K w := by
  constructor
  · intro h
    refine ⟨hk,h₀,hw,hb,fun t ht => ?_⟩
    obtain ⟨_,hr⟩ := h t ht 0
    exact necessary hc ht (hw t ht) (hb t ht) hr
  exact fun hm => solves hc (shear _) hm

def heat (g : Medium) (K : Closure) (u : Field) (T : ℝ) (x : X) :=
  ∫ t in (0:ℝ)..T, heatRate g K (u t x)

theorem measured {g : Medium} (hc : ∀ i, (g i).cv = 1) (M : ℝ)
    {K : Closure} (hk : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    {w : ℝ → ℝ} (hm : Mode K w) {T : ℝ} (hT : 0 ≤ T) (x : X) :
    heat g K (solution g M w) T x = accumulated (w T) := by
  rw [heat,← ContinuumSelect.heat_integral K w T hT hk hm.initial (fun s hs => hm.rate s hs.1)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hT]
  exact fun _ ht => rate_eq hc (shear _) hm ht.1 x

theorem gain_cont : Continuous (fun p : ℝ × ℝ => gain p.1 p.2) := by
  unfold gain
  fun_prop

theorem classified {g : Medium} (hc : ∀ i, (g i).cv = 1) {M : ℝ}
    {w : ℝ → ℝ} (h₀ : w 0 = 1) (hw : ∀ t, 0 ≤ t → 0 < w t)
    (hb : ∀ t, 0 ≤ t → w t ≤ d t) (h : Solves g gain (solution g M w))
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ c ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc 0 T, solution g M w t = solution g M (slip c) t := by
  have hm := (criterion hc M gain_ge w h₀ hw hb).mp h
  obtain ⟨c,ha,he⟩ := classification
    (solution_of_rate h₀ (fun s hs => hm.rate s hs.1)) hT
  refine ⟨c,ha,fun t ht => ?_⟩
  funext x
  simp only [solution,flow,he t ht]

end Kasumi.Continuum
#print axioms Kasumi.Continuum.necessary
#print axioms Kasumi.Continuum.criterion
#print axioms Kasumi.Continuum.measured
#print axioms Kasumi.Continuum.gain_cont
#print axioms Kasumi.Continuum.classified
