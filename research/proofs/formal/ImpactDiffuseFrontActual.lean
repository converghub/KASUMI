import ImpactDiffuseFrontPrimitive

/-!
Every axial base point is the actual trace of the weak solution. For every compatible common
caloric law all Eulerian row values agree, including the energy and strain currents.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
open Interface (Caloric)
open Interface.Germ (Agrees)
open Rail.Stability (tagged)

variable (D : Regime) (j : Bool) (x : X) {G : Plane → ℝ} {u : Caloric}

def alternative {D : Regime} (hg : Calorimetry.law (experiment D) G) :=
  tagged (fun p hp => (hg.stable p hp).1) (show (0:ℝ)<1 from one_pos)

theorem material_germ (hg : Calorimetry.law (experiment D) G) :
    Agrees (caloric D) (alternative hg) (columnX D j 0) (ent D j (x 2)) := by
  have he := Calorimetry.tagged_match (stable D) hg one_pos (encode_trace D j x)
  rw [specific] at he
  exact he

theorem trace_pressure (h : Vec) {s : ℝ} (hp : 0 < h 0) (ha : Agrees (caloric D) u (h 0) s) :
    loadX u h s = D.A / (h 0)^2 := by
  rw [loadX,(Interface.Germ.volume_slice ha).deriv_eq,(pressure_rate D _ _ hp).deriv,neg_neg]

theorem actual_row (ha : Agrees (caloric D) u (columnX D j 0) (ent D j (x 2)))
    (q : Flow.Qty) (k : Slot) :
    Flow.row (frozen D u (columnX D j) (velocity D j) (ent D j (x 2))) q k 0 =
      Flow.row (body D j) q k x := by
  have hp := trace_pressure D (columnX D j) (stretch_pos D j) ha
  have he := (Interface.Germ.agrees_value ha).trans (chart D _ _)
  cases q <;> cases k using Fin.cases <;>
    simp only [Flow.row,Flow.solidOnly,Piola.column,Piola.evolution,thermal,mass,
      total,momentum,traction,stress,kinetic,Fin.cases_zero,Fin.cases_succ,frozen,body,
      axial_trace,hp,he,exp_ent,if_true,zero_mul,mul_zero] <;> rfl

theorem actual_flux (ha : Agrees (caloric D) u (columnX D j 0) (ent D j (x 2)))
    (S : ℝ) (q : Flow.Qty) :
    Interface.normal (Flow.row (body D j) q) x ν S =
      fluxX D u (columnX D j) (velocity D j) (ent D j (x 2)) S q := by
  rw [← physical_flux D u _ _ _ S 0 (stretch_pos D j) q]
  simp only [Interface.normal,actual_row D j x ha]

theorem calibrated_flux (hg : Calorimetry.law (experiment D) G) (S : ℝ) (q : Flow.Qty) :
    Interface.normal (Flow.row (body D j) q) x ν S =
      fluxX D (alternative hg) (columnX D j) (velocity D j) (ent D j (x 2)) S q :=
  actual_flux D j x (material_germ D j x hg) S q

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.material_germ
#print axioms Kasumi.Impact.Atlas.DiffuseFront.trace_pressure
#print axioms Kasumi.Impact.Atlas.DiffuseFront.actual_row
#print axioms Kasumi.Impact.Atlas.DiffuseFront.actual_flux
#print axioms Kasumi.Impact.Atlas.DiffuseFront.calibrated_flux
