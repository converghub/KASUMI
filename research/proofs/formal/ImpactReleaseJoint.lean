import ImpactReleaseEdge
import ImpactReleaseGeometry

/-! Remove both internal axial faces, for any admissible test. Only
times strictly after the encounter matter in these surface integrals. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge MeasureTheory

variable {t e : ℝ} {L R : Row} (j : Channel) (ψ : Scalar) (b : Bool)

theorem join_exterior
    (he : L.east = R.west)
    (hf : ∀ z : X, t < z 0 → z 1 = pos L.east (z 0) →
      through (j.flow L.last) L.east.s z = through (j.flow R.first) L.east.s z) :
    exterior t e j ψ b (L.join R 0 0) = exterior t e j ψ b L + exterior t e j ψ b R := by
  have eqn : L.right t e j ψ = R.left t e j ψ := by
    rw [Row.left,Row.right,←he]
    apply integral_congr_ae
    filter_upwards [Apex.ae_footprint t e] with y hy
    rw [through_test,through_test,hf _ hy rfl]
  simp only [exterior,Row.left,Row.right,Row.east,Row.west,Row.first,Row.last,Row.volume] at eqn ⊢
  linear_combination -eqn

variable (d : Setup) {S : Stack} (w : Window S)

theorem exterior_split (hn : Expanding S) (i : Bool) :
    exterior S.arrive w.finish j ψ b (after d w b i) =
    exterior S.arrive w.finish j ψ b (sheet d b i (upstream w)) +
    exterior S.arrive w.finish j ψ b (cell d S b i) +
    exterior S.arrive w.finish j ψ b (sheet d b i (downstream w)) := by
  rw [after,join_exterior j ψ b rfl,join_exterior j ψ b rfl]
  · intro z ht hz
    change z 1 = pos (reverseLine S) (z 0) at hz
    rw [(positions hn).1] at hz
    exact front d S.water.post S.water.v S.depth S.arrive b i ht hz j _
  intro z ht hz
  change z 1 = pos (forward S) (z 0) at hz
  rw [(positions hn).2] at hz
  change _ = through (j.flow (wet d (S.water.out S.load) S.speed b i)) (forward S).s z
  rw [ends_equal d hn]
  exact rear d S.water.post S.water.v S.depth S.arrive b i (S.water.range _) ht hz j _

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.join_exterior
#print axioms Kasumi.Impact.Film.Release.exterior_split
