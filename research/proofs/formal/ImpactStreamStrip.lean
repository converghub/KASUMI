import ImpactStreamRows

/-! No axial or temporal boundary term is discarded: the two fan
edge fluxes cancel before the two strips are put together. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

def stripEquation (b : Bool) (j : Channel) (ψ : Scalar) (a e : ℝ) (R : Row) :=
  R.weak a e j ψ + R.addUp (rowSource j ψ) a e + j.weight * frontSource a e ψ R +
    sign b * inner a e j ψ b R

def stripBoundary (b : Bool) (j : Channel) (ψ : Scalar) (a e : ℝ) (R : Row) :=
  R.sectionAt j ψ e - R.sectionAt j ψ a + exterior a e j ψ b R

variable {d : Setup} {S : Stack} (w : Window S) (b i : Bool) (j : Channel)
    {a e : ℝ} {T : Ribbon} {ψ : Scalar} (hp : ContDiff ℝ 1 ψ)

include hp in
theorem strip_eq (ha : a < e) (h : Valid d a e T) :
    stripEquation b j ψ a e (sheet d b i T) = stripBoundary b j ψ a e (sheet d b i T) := by
  have k := stream_net j ha h b i hp
  dsimp only [net] at k
  rw [split_outward a e j ψ b] at k
  unfold stripEquation stripBoundary
  linarith only [k]

variable (d)

include hp in
theorem fan_eq (hn : Release.Expanding S) :
    stripEquation b j ψ S.arrive w.finish (Release.cell d S b i) =
      stripBoundary b j ψ S.arrive w.finish (Release.cell d S b i) := by
  have h : net S.arrive w.finish j ψ (Release.cell d S b i) =
      (Release.cell d S b i).addUp (rowSource j ψ) S.arrive w.finish := by
    unfold Release.cell
    rw [(Release.positions hn).1,(Release.positions hn).2]
    exact Release.weak_stream d _ _ _ _ b i j (S.water.range _) hn w.late hp
  rw [net,split_outward S.arrive w.finish j ψ b] at h
  have he : frontSource S.arrive w.finish ψ (Release.cell d S b i) = 0 := by
    simp [frontSource,Release.cell,Row.surfaces,Row.heat]
  rw [stripEquation,stripBoundary,he]
  linarith only [h]

theorem strip_join (a e : ℝ) (ψ : Scalar) (L R : Row) :
    stripEquation b j ψ a e (L.join R 0 0) =
      stripEquation b j ψ a e L + stripEquation b j ψ a e R := by
  simp only [stripEquation,Row.weak,Row.volume,Row.addUp,frontSource,Row.surfaces,Row.heat,
    Film.inner,mul_zero]
  ring

include hp in
theorem final_eq (h : S.Oriented) :
    stripEquation b j ψ S.arrive w.finish (lastRow d w b i) =
      stripBoundary b j ψ S.arrive w.finish (lastRow d w b i) := by
  unfold lastRow
  split
  · rename_i hn
    have he := Release.exterior_split j ψ b d w hn i
    rw [Release.after,strip_join,strip_join,
      strip_eq b i j hp w.late (Release.before_valid d w hn),
      fan_eq d w b i j hp hn,strip_eq b i j hp w.late (Release.ahead_valid d w h)]
    rw [Release.after] at he
    simp only [stripBoundary,he,Row.sectionAt,Row.volume]
    ring
  rename_i hn
  exact strip_eq b i j hp w.late (coupled_valid d w h (le_of_not_gt hn))

include hp in
theorem strip_closure (h : S.Oriented) :
    rowSum d w b i (stripEquation b j ψ) =
      (lastRow d w b i).sectionAt j ψ w.finish -
      (sheet d b i (waiting w)).sectionAt j ψ w.start +
      rowSum d w b i (fun l r R => exterior l r j ψ b R) := by
  rw [rowSum,rowSum,strip_eq b i j hp w.early (waiting_valid d w),
    strip_eq b i j hp S.time_pos (crossing_valid d w),final_eq d w b i j hp h]
  simp only [stripBoundary,first_slice,last_trace]
  ring

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.strip_eq
#print axioms Kasumi.Impact.Solution.fan_eq
#print axioms Kasumi.Impact.Solution.strip_join
#print axioms Kasumi.Impact.Solution.final_eq
#print axioms Kasumi.Impact.Solution.strip_closure
