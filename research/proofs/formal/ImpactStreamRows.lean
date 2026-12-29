import ImpactStream

/-! A single selection of the terminal row is used for work,
divergence, boundary traces, shocks and slip on the two strips. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (j : Channel)

def lastRow := if S.water.delta S.load < 0 then Release.after d w b i
  else sheet d b i (coupled w)

def rowSum (f : ℝ → ℝ → Row → ℝ) :=
  f w.start 0 (sheet d b i (waiting w)) + f 0 S.arrive (sheet d b i (crossing w)) +
    f S.arrive w.finish (lastRow d w b i)

theorem last_ends : (lastRow d w b i).west = still w.left ∧
    (lastRow d w b i).east = still w.right := by
  unfold lastRow
  split
  · exact ⟨w.gas_ends.1,rfl⟩
  exact (sheet_ends d w b i).2.2.2.2

theorem last_trace (ψ : Scalar) :
    (sheet d b i (crossing w)).sectionAt j ψ S.arrive =
      (lastRow d w b i).sectionAt j ψ S.arrive := by
  unfold lastRow
  split
  · exact Release.continuous_time d w b i j ψ
  exact second_slice d w j b i ψ

theorem stream_integral {g : Body → Scalar} (h : S.Oriented)
    (hg : LocalIntegral g) (hs : SmoothIntegral g)
    (hm : Release.Expanding S → IntegrableOn (g ((Release.fanPair d b S).phase i))
      (Release.fanRegion w) volume) :
    IntegrableOn (fun z => g (field d w b i z) z) w.box volume ∧
    (∫ z in w.box, g (field d w b i z) z) = rowSum d w b i (fun a e R => R.addUp g a e) := by
  unfold field rowSum lastRow
  split
  · rename_i hn
    obtain ⟨hi,he⟩ := Release.field_integral d w b i h hn hg hs (hm hn)
    refine ⟨hi,he.trans ?_⟩
    simp only [Release.throughout,Release.early,Release.after,Row.addUp,Row.volume]
    ring
  rename_i hn
  exact Film.field_integral d w b i h (le_of_not_gt hn) hg hs

def streamFlux : Current := fun k z => j.flow (field d w b i z) k z

def streamBulk (ψ : Scalar) : Scalar := fun z => ψ z * streamSource j i (pair d w b z) z

variable {ψ : Scalar} (h : S.Oriented) (hp : ContDiff ℝ 1 ψ)

include h hp in
theorem stream_work :
    IntegrableOn (Wedge.work ψ (streamFlux d w b i j)) w.box volume ∧
    (∫ z in w.box, Wedge.work ψ (streamFlux d w b i j) z) =
      rowSum d w b i (fun a e R => R.weak a e j ψ) := by
  refine stream_integral d w b i (g := fun B => Wedge.work ψ (j.flow B)) h
    (fun p => (p.integrable j hp).1)
    (fun ho hr _ => (regular_chart hr j).work_integrable ho hp) ?_
  intro hn
  rw [Release.fanRegion,(Release.positions hn).1,(Release.positions hn).2]
  exact (Release.regular d S.water.post S.water.v S.depth S.arrive b i (e := w.finish)
    (S.water.range S.load) hn j).work_integrable
    (Release.widening S.water.post S.water.v S.depth S.arrive (S.water.range S.load) hn) hp

include h hp in
theorem stream_body :
    IntegrableOn (streamBulk d w b i j ψ) w.box volume ∧
    (∫ z in w.box, streamBulk d w b i j ψ z) =
      rowSum d w b i (fun a e R => R.addUp (rowSource j ψ) a e) := by
  have hf (hn : Release.Expanding S) :
      IntegrableOn (rowSource j ψ ((Release.fanPair d b S).phase i)) (Release.fanRegion w) volume := by
    rw [Release.fanRegion,(Release.positions hn).1,(Release.positions hn).2]
    exact (Release.regular d S.water.post S.water.v S.depth S.arrive b i (e := w.finish)
      (S.water.range S.load) hn j).source_integrable
      (Release.widening S.water.post S.water.v S.depth S.arrive (S.water.range S.load) hn) hp
  obtain ⟨hi,he⟩ := stream_integral d w b i h (source_gas j hp) (source_smooth j hp) hf
  have hm : (fun z => rowSource j ψ (field d w b i z) z) =ᵐ[volume.restrict w.box]
      streamBulk d w b i j ψ := by
    filter_upwards [Film.Second.box_ae w] with z hz
    rw [rowSource,←field_phase,stream_div j i (local_solution d w b i z h hz).1]
    rfl
  exact ⟨hi.congr hm,(integral_congr_ae hm.symm).trans he⟩

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.last_ends
#print axioms Kasumi.Impact.Solution.last_trace
#print axioms Kasumi.Impact.Solution.stream_integral
#print axioms Kasumi.Impact.Solution.stream_work
#print axioms Kasumi.Impact.Solution.stream_body
