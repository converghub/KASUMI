import ImpactCoarseActual

/-! The physical ledger is reproduced by integrating the selected fields,
including release fans, at both ends of the observation box. The signed
space error splits into the change of projection bias and the discrepancy
between a semidiscrete trajectory and the exact projections. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Film MeasureTheory CompareFV

abbrev Stream := Bool × Bool

variable (d : Setup) {S : Stack} (w : Window S)

def streams (t : ℝ) (i : Stream) := stateAt d w i.1 i.2 t
def stored (t : ℝ) := ∑ i, thermalCell (streams d w t i) (domain w)

theorem stored_eq (h : S.Oriented) {t : ℝ} (ht : t ∈ Set.Icc w.start w.finish) :
    stored d w t = four fun b i => (row d w b i t).sectionAt .caloric 1 t := by
  unfold stored Stream
  rw [Fintype.sum_prod_type]
  simp only [streams,Fintype.sum_bool,actual_thermal d w _ _ h ht,four,both]
  ring

theorem start_storage (h : S.Oriented) :
    stored d w w.start = (Solution.ledger d w).first := by
  rw [stored_eq d w h ⟨le_rfl,(ordered_time w).le⟩]
  simp only [row,if_pos (w.early.trans S.time_pos).le,if_pos w.early.le,Solution.ledger]
  split <;> rfl

theorem finish_storage (h : S.Oriented) :
    stored d w w.finish = (Solution.ledger d w).last := by
  rw [stored_eq d w h ⟨(ordered_time w).le,le_rfl⟩]
  simp only [row,if_neg (not_le.mpr w.late),terminalRow,Solution.ledger]
  split <;> rfl

variable {C : Type*} [Fintype C] (ν : C → Measure Vec)

def projectionBias (t : ℝ) := bias (streams d w t) ν
def coarseStorage (t : ℝ) := ∑ j, ∑ i, resolved (streams d w t i) (ν j)
def shift := projectionBias d w ν w.finish - projectionBias d w ν w.start

theorem coarse_internal (t : ℝ) (T : C → Stream → ℝ) :
    FaceHeat.internal (project (streams d w t) ν T) = coarseStorage d w ν t := by
  rw [FaceHeat.unpack]
  rfl

theorem error_at (h : S.Oriented) (hm : domain w = ∑ j, ν j)
    {t : ℝ} (ht : t ∈ Set.Icc w.start w.finish) :
    coarseStorage d w ν t - stored d w t = projectionBias d w ν t ∧
    0 ≤ projectionBias d w ν t := by
  have hs (i : Stream) : Moments (streams d w t i) (domain w) :=
    actual_moments d w _ _ h ht
  rw [←coarse_internal d w ν t (fun _ _ => 1)]
  exact ⟨projection_identity hs hm _,bias_nonneg hs hm⟩

theorem bias_change (h : S.Oriented) (hm : domain w = ∑ j, ν j) :
    coarseStorage d w ν w.finish - coarseStorage d w ν w.start - Solution.storage d w =
      shift d w ν := by
  have ha := (error_at d w ν h hm ⟨le_rfl,(ordered_time w).le⟩).1
  have he := (error_at d w ν h hm ⟨(ordered_time w).le,le_rfl⟩).1
  rw [shift,←he,←ha,start_storage d w h,finish_storage d w h,←Solution.storage_change d w h]
  ring

theorem shift_bounds (h : S.Oriented) (hm : domain w = ∑ j, ν j) :
    -projectionBias d w ν w.start ≤ shift d w ν ∧
    shift d w ν ≤ projectionBias d w ν w.finish := by
  have ha := (error_at d w ν h hm ⟨le_rfl,(ordered_time w).le⟩).2
  have he := (error_at d w ν h hm ⟨(ordered_time w).le,le_rfl⟩).2
  unfold shift
  constructor <;> linarith only [ha,he]

theorem heat_reading (h : S.Oriented) (hm : domain w = ∑ j, ν j) :
    let m := Solution.ledger d w
    coarseStorage d w ν w.finish - coarseStorage d w ν w.start + m.exterior - m.work =
      (∑ i, Solution.heating d w ones i) + shift d w ν := by
  intro m
  have hc := (Solution.five d w h).1
  have he := bias_change d w ν h hm
  rw [←Solution.storage_change d w h] at he
  rw [Solution.totals d w h,Fin.sum_univ_five]
  change _ = m.front + m.drag + m.fluid + m.solid + m.slip + _
  unfold m
  linarith only [hc,he]

variable {F P A : Type*} [Fintype F] [Fintype P] [Fintype A]
  {g : P → StiffPhase.EOS} {M : Scheme C F P A}
  {q : ℝ → FaceHeat.State C P A} {t : ℕ → ℝ}
  {v z : ℕ → FaceHeat.State C P A} {N : ℕ}

def mismatch (q : ℝ → FaceHeat.State C P A) (s : ℝ) :=
  FaceHeat.internal (q s) - coarseStorage d w ν s

theorem signed_space (h : S.Oriented) (hm : domain w = ∑ j, ν j)
    (tr : Trial g M q t v z N w.start w.finish) :
    let x := Balance.allocation M q t v z N w.start w.finish (Solution.ledger d w)
    x 5 = shift d w ν + (mismatch d w ν q w.finish - mismatch d w ν q w.start) ∧
    x 6 = FaceHeat.internal (v N) - FaceHeat.internal (q w.finish) ∧
    x 7 = FaceHeat.internal (z N) - FaceHeat.internal (v N) := by
  intro x
  obtain ⟨_,hx,hy,hz,_⟩ := allocation (Solution.five d w h) (ordered_time w).le tr
  refine ⟨?_,hy,hz⟩
  unfold x
  rw [hx,tr.initial.2,Solution.storage_change d w h,←bias_change d w ν h hm]
  unfold mismatch
  ring

theorem space_shift_iff (h : S.Oriented) (hm : domain w = ∑ j, ν j)
    (tr : Trial g M q t v z N w.start w.finish) :
    Balance.allocation M q t v z N w.start w.finish (Solution.ledger d w) 5 =
      shift d w ν ↔ mismatch d w ν q w.finish = mismatch d w ν q w.start := by
  rw [(signed_space d w ν h hm tr).1,add_eq_left,sub_eq_zero]

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.stored_eq
#print axioms Kasumi.Impact.Coarse.start_storage
#print axioms Kasumi.Impact.Coarse.finish_storage
#print axioms Kasumi.Impact.Coarse.coarse_internal
#print axioms Kasumi.Impact.Coarse.error_at
#print axioms Kasumi.Impact.Coarse.bias_change
#print axioms Kasumi.Impact.Coarse.shift_bounds
#print axioms Kasumi.Impact.Coarse.heat_reading
#print axioms Kasumi.Impact.Coarse.signed_space
#print axioms Kasumi.Impact.Coarse.space_shift_iff
