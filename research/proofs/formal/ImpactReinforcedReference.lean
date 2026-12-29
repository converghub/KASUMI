import ImpactReinforcedCriterion

/-! Every reference trace and every chart agreeing with its local
germ passes the curvature criterion. No compact interval of pressure
jumps or entropy labels is needed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig phase stretchJ entropy thermalEOS)
open Interface.Germ (Agrees)
open scoped ContDiff

theorem stiff_smooth (g : StiffPhase.EOS) {z : ℝ} (hz : 0 < z) :
    Interface.Germ.Smooth (thermalEOS g hz) := by
  intro p hp
  have ht : 0 < p.1 := hp
  apply ContDiffAt.contDiffWithinAt
  have h₁ : ContDiffAt ℝ ∞ (fun y : Pair => Rail.adiabat g z y.2 y.1) p :=
    (((contDiffAt_snd.mul contDiffAt_const).div_const g.cv).sub
      (contDiffAt_const.mul (contDiffAt_fst.log ht.ne'))).exp
  exact ((((h₁.div_const (g.γ - 1)).add contDiffAt_const).mul contDiffAt_fst).add contDiffAt_const)

variable {r : Rig} {j i : Bool} {x : X} {u : Interface.Caloric}

theorem matched_regular {z : ℝ} (hz : 0 < z)
    (h : Agrees (thermalEOS (phase r true j).g hz) u (phase r true j).ρ⁻¹
      (entropy (phase r true j) z)) :
    ContDiffAt ℝ 2 (chart u) (r.o.ρ⁻¹*stretchJ r j,entropy (phase r true j) z) := by
  rw [phase_reference]
  exact (chart_regular (stiff_smooth _ hz) (p := ((phase r true j).ρ⁻¹,entropy (phase r true j) z))
    (inv_pos.mpr (phase r true j).density)).congr_of_eventuallyEq h

theorem matched_floor (hx : x ∈ Rail.domain r.d) (hy : 0 ≤ x 2)
    (h : Agrees (thermalEOS (phase r true j).g (Rail.factor_pos i x hx.2.2)) u
      (phase r true j).ρ⁻¹ (entropy (phase r true j) (Rail.factor i x))) :
    SupportsChart u r.o.ρ⁻¹ (stretchJ r j) (entropy (phase r true j) (Rail.factor i x))
      (mixedMargin r / 2) :=
  chart_necessary (i := i) (mixed_margin_pos r) (twin_flat (base_twin r) _ _)
    (matched_regular _ h) (elliptic j i le_rfl hx hy h)

def reference (r : Rig) (x : X) (hx : x ∈ Rail.domain r.d) (hy : 1 ≤ x 2)
    (j i : Bool) : Trace r where
  q := r
  family := family_self r
  j := j
  i := i
  x := x
  inside := hx
  upper := hy
  u := thermalEOS (phase r true j).g (Rail.factor_pos i x hx.2.2)
  s := entropy (phase r true j) (Rail.factor i x)
  smooth := matched_regular _ EventuallyEq.rfl

theorem reference_passes (r : Rig) (x : X) (hx : x ∈ Rail.domain r.d) (hy : 1 ≤ x 2)
    (j i : Bool) :
    ThermalFloor {reference r x hx hy j i} (mixedMargin r / 2) := by
  intro t ht
  rw [show t = _ from mem_singleton_iff.mp ht]
  exact matched_floor (i := i) (j := j) hx (zero_le_one.trans hy) EventuallyEq.rfl

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.stiff_smooth
#print axioms Kasumi.Impact.Atlas.Reinforced.matched_regular
#print axioms Kasumi.Impact.Atlas.Reinforced.matched_floor
#print axioms Kasumi.Impact.Atlas.Reinforced.reference_passes
