import ImpactCoarseSection

/-! Integrability on every spatial section of the selected solution.
Only an actually open fan is used. At either event the earlier row
owns the time trace. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory

theorem eqs_point {B : Body} {z : X} {f : Vec} {s : ℝ} (h : Equations B z f s) :
    SmoothPoint B z := by
  refine ⟨h.density,fun j => ?_⟩
  cases j with
  | density => exact (h.m 0).continuousAt
  | impulse k => exact (h.p k 0).continuousAt
  | energy => exact (h.e 0).continuousAt
  | caloric => exact (h.u 0).continuousAt

variable {a t e : ℝ}

theorem gas_good {G : Row} (h : G.valid a e) (ha : a < t) (he : t ≤ e) : Good t G := by
  induction G with
  | cell l r B =>
    change Panel a e l r B at h
    exact ⟨h.ordered t ⟨ha.le,he⟩,fun p hp =>
      eqs_point (h.in_region _ (embed_region ⟨ha.le,he⟩ hp) ha).equations⟩
  | join L R c q ihl ihr =>
    rw [Row.valid] at h
    exact ⟨ihl h.1,ihr h.2.1,h.2.2.1⟩

theorem ribbon_good {d : Setup} {T : Ribbon} (h : Valid d a e T) (b i : Bool)
    (ha : a < t) (he : t ≤ e) : Good t (sheet d b i T) := by
  induction T with
  | gas R => exact gas_good h.1 ha he
  | liquid l r A u => exact ⟨h t ⟨ha.le,he⟩,fun _ _ =>
      eqs_point ((bath_system d A u b _).eqs i)⟩
  | solid l r A v => exact ⟨h.1 t ⟨ha.le,he⟩,fun _ _ =>
      eqs_point (plate_equations d A h.2 b _)⟩
  | join L R c q ihl ihr =>
    rw [Valid] at h
    exact ⟨ihl h.1,ihr h.2.1,(h.2.2 b i).1⟩

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

def row (t : ℝ) : Row :=
  if t ≤ S.arrive then
    if t ≤ 0 then sheet d b i (waiting w) else sheet d b i (crossing w)
  else terminalRow d w b i

def stateAt (t : ℝ) := snapshot t (Solution.field d w b i)
abbrev domain := slab w.left w.right

theorem row_field (t : ℝ) (p : Vec) : Solution.field d w b i (embed t p) =
    (row d w b i t).atPoint (embed t p) := by
  rw [Solution.field,row,terminalRow]
  split <;> simp only [Film.field,Release.field,show embed t p 0 = t from rfl]
  all_goals split_ifs <;> rfl

theorem row_actual (t : ℝ) :
    stateAt d w b i t = snapshot t (row d w b i t).atPoint := by
  simp only [stateAt,snapshot,row_field]

theorem initial_good (ht : t ∈ Set.Icc w.start 0) : Good t (sheet d b i (waiting w)) := by
  have hp := S.gas.before_smooth S.gasSignal 0 0 S.gas_signal
  have hq := S.gas.incoming_smooth S.f 0 0 S.smooth_f
  have hl : pos (still 0) t ≤ pos (still S.depth) t := by
    rw [still_pos,still_pos]
    exact S.deep.le
  have hr : pos (still S.depth) t ≤ pos (still w.right) t := by
    rw [still_pos,still_pos]
    exact w.right_gt.le
  exact ⟨⟨⟨w.incoming.1 _ ht,fun _ _ => eqs_point (hp.interior _).equations⟩,
    ⟨w.incoming.2 _ ht,fun _ _ => eqs_point (hq.interior _).equations⟩,rfl⟩,
    ⟨⟨hl,fun _ _ => eqs_point ((bath_system d S.liquid 0 b _).eqs i)⟩,
      ⟨hr,fun _ _ => eqs_point (plate_equations d S.solid S.solid.speed b _)⟩,rfl⟩,rfl⟩

theorem release_good (h : S.Oriented) (hn : Release.Expanding S)
    (ha : S.arrive < t) (he : t ≤ w.finish) : Good t (Release.after d w b i) := by
  have hg := ribbon_good (Release.before_valid d w hn) b i ha he
  have hs := ribbon_good (Release.ahead_valid d w h) b i ha he
  have hf : Good t (Release.cell d S b i) := by
    refine ⟨Release.fan_ordered w hn t ⟨ha.le,he⟩,fun p hp => ?_⟩
    have hz : embed t p ∈ Release.fanRegion w := embed_region ⟨ha.le,he⟩ hp
    have hc := Release.fan_sound w _ hn hz ha
    exact eqs_point ((Release.flow d _ _ _ _ b ha hc).eqs i)
  exact ⟨⟨hg,hf,rfl⟩,hs,rfl⟩

theorem actual_good (h : S.Oriented) (ht : t ∈ Set.Icc w.start w.finish) :
    Good t (row d w b i t) := by
  rw [row]
  split
  · rename_i ha
    split
    · exact initial_good d w b i ⟨ht.1,by assumption⟩
    exact ribbon_good (crossing_valid d w) b i (lt_of_not_ge (by assumption)) ha
  rename_i ha
  rw [terminalRow]
  split
  · exact release_good d w b i h (by assumption) (lt_of_not_ge ha) ht.2
  exact ribbon_good (coupled_valid d w h (le_of_not_gt (by assumption))) b i
    (lt_of_not_ge ha) ht.2

theorem row_domain (t : ℝ) : sectionMeasure t (row d w b i t) = domain w := by
  have hw : (row d w b i t).west = still w.left := by
    unfold row terminalRow
    split_ifs
    · rfl
    all_goals exact w.gas_ends.1
  have he : (row d w b i t).east = still w.right := by
    unfold row terminalRow
    split_ifs <;> rfl
  rw [sectionMeasure,hw,he,still_pos,still_pos]

theorem actual_moments (h : S.Oriented) (ht : t ∈ Set.Icc w.start w.finish) :
    Moments (stateAt d w b i t) (domain w) := by
  rw [row_actual,←row_domain d w b i t]
  exact row_moments (actual_good d w b i h ht)

theorem actual_thermal (h : S.Oriented) (ht : t ∈ Set.Icc w.start w.finish) :
    thermalCell (stateAt d w b i t) (domain w) =
      (row d w b i t).sectionAt .caloric 1 t := by
  rw [row_actual,←row_domain d w b i t]
  exact (channel_section (actual_good d w b i h ht) .caloric).2

theorem actual_energy (h : S.Oriented) (ht : t ∈ Set.Icc w.start w.finish) :
    energyCell (stateAt d w b i t) (domain w) +
      (∫ p, potentialDensity t (Solution.field d w b i) p ∂domain w) =
      (row d w b i t).sectionAt .energy 1 t := by
  rw [row_actual,←row_domain d w b i t]
  have hp : potentialDensity t (Solution.field d w b i) =
      potentialDensity t (row d w b i t).atPoint := by
    funext p
    simp only [potentialDensity,row_field]
  rw [hp]
  exact row_elastic (actual_good d w b i h ht)

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.eqs_point
#print axioms Kasumi.Impact.Coarse.gas_good
#print axioms Kasumi.Impact.Coarse.ribbon_good
#print axioms Kasumi.Impact.Coarse.row_field
#print axioms Kasumi.Impact.Coarse.row_actual
#print axioms Kasumi.Impact.Coarse.initial_good
#print axioms Kasumi.Impact.Coarse.release_good
#print axioms Kasumi.Impact.Coarse.actual_good
#print axioms Kasumi.Impact.Coarse.row_domain
#print axioms Kasumi.Impact.Coarse.actual_moments
#print axioms Kasumi.Impact.Coarse.actual_thermal
#print axioms Kasumi.Impact.Coarse.actual_energy
