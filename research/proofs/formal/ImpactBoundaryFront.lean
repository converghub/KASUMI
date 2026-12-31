import ImpactTracerHeat

/-! Work on moving fronts, including the pressure contribution at the
plate. The acoustic expansion edges and both material contacts carry
zero work. The tests may be nonzero on the entire exterior. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Wedge Film

def jumps (ψ : Scalar) (a e : ℝ) (R : Row) :=
  R.surfaces (fun l c _ => span a e l ψ * c)

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

def located (ψ : Scalar) :=
  span w.start 0 (path 0 0 S.gas.s) ψ * S.gas.a.work S.gas.d +
  span 0 w.finish (path 0 0 (S.gas.tip S.liquid.load)) ψ * S.gas.reflectWork S.liquid.load +
  span 0 S.arrive (path 0 0 S.water.s) ψ * S.liquid.work S.water.d +
  span S.arrive w.finish (path S.depth S.arrive (S.water.tip S.load)) ψ *
    S.water.reflectWork S.load +
  span S.arrive w.finish (path S.depth S.arrive S.solid.c) ψ * (S.solid.p * S.speed)

theorem gas_jumps (a e : ℝ) (ψ : Scalar) :
    jumps ψ a e w.gas =
      span a e (path 0 0 (S.gas.tip S.liquid.load)) ψ * S.gas.reflectWork S.liquid.load := by
  exact add_left_cancel (S.gas.track_reversible S.liquid.load S.gasSignal 0 0
    (still w.left) (path 0 0 S.water.v) ψ a e)

theorem liquid_jumps (S : Stack) (hn : Nonexpanding S) (a e : ℝ) (ψ : Scalar) :
    jumps ψ a e (sheet d b i (returnFlow S)) =
      span a e (path S.depth S.arrive (S.water.tip S.load)) ψ * S.water.reflectWork S.load := by
  rw [returnFlow]
  split
  · rename_i hx
    rw [(S.water.no_source S.load hx.le).1,mul_zero]
    rfl
  rw [Incident.tip,if_neg (not_lt.mpr hn)]
  simp only [jumps,reverseLine,sheet,Row.surfaces,Row.east,zero_add]

theorem surface_rows (φ : Bool → Scalar) :
    Solution.surface d w φ =
      four (fun r k => Solution.rowSum d w r k (jumps (φ r))) := by
  rw [Solution.surface]
  split
  · rename_i hn
    simp only [Solution.rowSum,Solution.lastRow,if_pos hn,jumps,Release.frontWork,
      Release.throughout,Release.early,Release.after,Release.cell,Row.surfaces,
      mul_zero,add_zero,four,both]
    ring
  rename_i hn
  simp only [Solution.rowSum,Solution.lastRow,if_neg hn,jumps,frontWork,timeline,four,both]
  ring

theorem stream_locations {ψ : Scalar} (hp : Continuous ψ) :
    Solution.rowSum d w b i (jumps ψ) = located w ψ := by
  have hg := fun a e => gas_jumps w a e ψ
  unfold jumps at hg
  rw [Solution.rowSum,Solution.lastRow,located,span_add S.time_pos.le w.late.le _ hp]
  split
  · rename_i hn
    rw [(S.water.no_source S.load hn.le).1]
    simp only [jumps,waiting,initialGas,crossing,travel,sheet,Release.after,Release.upstream,
      Release.cell,Release.downstream,moving,support,Row.surfaces,Row.east,hg,
      zero_add,add_zero,mul_zero]
    ring
  rename_i hn
  have hl := liquid_jumps d b i S (le_of_not_gt hn) S.arrive w.finish ψ
  unfold jumps at hl
  simp only [jumps,waiting,initialGas,crossing,travel,sheet,coupled,moving,support,
    Row.surfaces,Row.east,hg,hl,zero_add,add_zero,mul_zero]
  ring

theorem surface_locations {φ : Bool → Scalar} (hp : ∀ r, Continuous (φ r)) :
    Solution.surface d w φ = 2 * both (fun r => located w (φ r)) := by
  rw [surface_rows]
  simp only [four,both,fun r k => stream_locations d w r k (hp r)]
  ring

def weightedJumps (f : ℝ → ℝ) :=
  (∫ t in w.start..0, f t) * S.gas.a.work S.gas.d +
  (∫ t in (0:ℝ)..w.finish, f t) * S.gas.reflectWork S.liquid.load +
  (∫ t in (0:ℝ)..S.arrive, f t) * S.liquid.work S.water.d +
  (∫ t in S.arrive..w.finish, f t) * (S.water.reflectWork S.load + S.solid.p * S.speed)

theorem surface_marginal {f : ℝ → ℝ} (hf : Continuous f) :
    Solution.surface d w (Solution.timeTest f) = 4 * weightedJumps w f := by
  rw [surface_locations d w (φ := Solution.timeTest f) (fun _ => hf.comp (continuous_apply 0))]
  have ht {a e : ℝ} (ha : a ≤ e) (l : Line) (b : Bool) :
      span a e l (Solution.timeTest f b) = ∫ t in a..e, f t := Solution.span_moment ha l f
  simp only [both,located,ht w.early.le,ht (S.time_pos.trans w.late).le,ht S.time_pos.le,
    ht w.late.le,weightedJumps]
  ring

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.gas_jumps
#print axioms Kasumi.Impact.Boundary.liquid_jumps
#print axioms Kasumi.Impact.Boundary.surface_rows
#print axioms Kasumi.Impact.Boundary.stream_locations
#print axioms Kasumi.Impact.Boundary.surface_locations
#print axioms Kasumi.Impact.Boundary.surface_marginal
