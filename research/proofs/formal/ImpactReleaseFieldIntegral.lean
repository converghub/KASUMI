import ImpactReleaseFieldSystem

/-! Integrate a function of the selected mixture over the full box.
The reflected fan carries its own integral on the physical wedge.
No regularity at the collapsed apex is required. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)
  {f : Mixture Bool → Scalar} {V : ℝ → ℝ → Ribbon → ℝ}

theorem after_integral (h : S.Oriented) (hn : Expanding S) (hf : PairIntegral d b f V)
    (hm : IntegrableOn (f (fanPair d b S)) (fanRegion w) MeasureTheory.volume) :
    let u : Scalar := fun z => f (afterPair d w b z) z
    IntegrableOn u (region S.arrive w.finish (still w.left) (still w.right)) MeasureTheory.volume ∧
    bulk S.arrive w.finish (still w.left) (still w.right) u =
      V S.arrive w.finish (upstream w) + V S.arrive w.finish (downstream w) +
        bulk S.arrive w.finish (reverseLine S) (forward S) (f (fanPair d b S)) := by
  have hl : Ordered S.arrive w.finish (still w.left) (reverseLine S) := by
    have k := sheet_ordered (before_valid d w hn) b false
    rw [show (sheet d b false (upstream w)).west = still w.left from w.gas_ends.1] at k
    exact k
  have hr : Ordered S.arrive w.finish (forward S) (still w.right) :=
    sheet_ordered (ahead_valid d w h) b false
  obtain ⟨il,pl⟩ := sheet_integral (before_valid d w hn) b hf
  obtain ⟨ir,pr⟩ := sheet_integral (ahead_valid d w h) b hf
  rw [show (sheet d b false (upstream w)).west = still w.left from w.gas_ends.1,
    show (sheet d b false (upstream w)).east = reverseLine S from rfl] at il pl
  rw [show (sheet d b false (downstream w)).west = forward S from rfl,
    show (sheet d b false (downstream w)).east = still w.right from rfl] at ir pr
  let k : Scalar := fun z => if z 1 ≤ pos (reverseLine S) (z 0) then
    f (ribbonPair d b z (upstream w)) z else f (fanPair d b S) z
  have ho := fan_ordered w hn
  have ht : Ordered S.arrive w.finish (still w.left) (forward S) :=
    fun t ht => (hl t ht).trans (ho t ht)
  obtain ⟨it,pt⟩ := Partition.merge_space (k := k) hl ho il hm (fun _ => rfl)
  dsimp only
  rw [add_right_comm,←pl,←pr,←pt]
  refine Partition.merge_space ht hr it ir ?_
  intro z
  unfold afterPair k
  split_ifs <;> rfl

theorem pair_integral (h : S.Oriented) (hn : Expanding S) (hf : PairIntegral d b f V)
    (hm : IntegrableOn (f (fanPair d b S)) (fanRegion w) MeasureTheory.volume) :
    IntegrableOn (fun z => f (fieldPair d w b z) z) w.box MeasureTheory.volume ∧
    (∫ z in w.box, f (fieldPair d w b z) z) = throughout w V +
      bulk S.arrive w.finish (reverseLine S) (forward S) (f (fanPair d b S)) := by
  obtain ⟨l₀,r₀,l₁,r₁,_⟩ := sheet_ends d w b false
  obtain ⟨il,pl⟩ := sheet_integral (waiting_valid d w) b hf
  obtain ⟨im,pm⟩ := sheet_integral (crossing_valid d w) b hf
  obtain ⟨ir,pr⟩ := after_integral d w b h hn hf hm
  rw [l₀,r₀] at il pl
  rw [l₁,r₁] at im pm
  have ho (s t : ℝ) : Ordered s t (still w.left) (still w.right) := by
    intro z _
    rw [still_pos,still_pos]
    exact w.left_neg.le.trans (S.deep.le.trans w.right_gt.le)
  let k : Scalar := fun z => if z 0 ≤ 0 then f (ribbonPair d b z (waiting w)) z
    else f (ribbonPair d b z (crossing w)) z
  obtain ⟨it,pt⟩ := Partition.merge_time (k := k) w.early.le S.time_pos.le
    (ho _ _) (ho _ _) il im (fun _ => rfl)
  rw [throughout,add_assoc,←pr,early,←pl,←pm,←pt]
  refine Partition.merge_time (w.early.le.trans S.time_pos.le) w.late.le
    (ho _ _) (ho _ _) it ir ?_
  intro z
  unfold fieldPair k
  split_ifs <;> rfl

theorem field_integral {g : Body → Scalar} (h : S.Oriented) (hn : Expanding S)
    (hg : LocalIntegral g) (hs : SmoothIntegral g)
    (hm : IntegrableOn (g ((fanPair d b S).phase i)) (fanRegion w) MeasureTheory.volume) :
    IntegrableOn (fun z => g (field d w b i z) z) w.box MeasureTheory.volume ∧
    (∫ z in w.box, g (field d w b i z) z) =
      throughout w (fun a e T => (sheet d b i T).addUp g a e) +
        (cell d S b i).addUp g S.arrive w.finish := by
  simp only [←field_phase]
  refine pair_integral d w b (f := fun m => g (m.phase i)) h hn ?_ hm
  exact ⟨fun hR => Row.integral hR hg,
    fun ho A u => ⟨hs ho (wet_smooth d A u b i) (wet_work d A u b i),rfl⟩,
    fun ho A v _ => ⟨hs ho (plate_smooth d A v b) (plate_work d A v b),rfl⟩,
    fun _ _ _ _ _ _ => rfl⟩

theorem field_work (j : Channel) {φ : Scalar} (h : S.Oriented) (hn : Expanding S)
    (hp : ContDiff ℝ 1 φ) :
    IntegrableOn (Wedge.work φ (flux d w b i j)) w.box MeasureTheory.volume ∧
    (∫ z in w.box, Wedge.work φ (flux d w b i j) z) =
      throughout w (fun a e T => (sheet d b i T).weak a e j φ) +
        (cell d S b i).weak S.arrive w.finish j φ := by
  refine field_integral d w b i (g := fun B => Wedge.work φ (j.flow B)) h hn
    (fun p => (p.integrable j hp).1)
    (fun ho hr _ => (regular_chart hr j).work_integrable ho hp) ?_
  rw [fanRegion,(positions hn).1,(positions hn).2]
  exact (regular d S.water.post S.water.v S.depth S.arrive b i (e := w.finish)
    (S.water.range S.load) hn j).work_integrable
    (widening S.water.post S.water.v S.depth S.arrive (S.water.range S.load) hn) hp

theorem field_dilation {φ : Scalar} (h : S.Oriented) (hn : Expanding S)
    (hp : ContDiff ℝ 1 φ) :
    IntegrableOn (fun z => φ z * reversible (field d w b i z) z) w.box MeasureTheory.volume ∧
    (∫ z in w.box, φ z * reversible (field d w b i z) z) =
      throughout w (fun a e T => (sheet d b i T).compression a e φ) +
        (cell d S b i).compression S.arrive w.finish φ := by
  refine field_integral d w b i (g := fun B z => φ z * reversible B z) h hn
    (fun p => (p.integrable .caloric hp).2) ?_ ?_
  · intro a e l r B _ _ hw
    simp only [hw,mul_zero]
    exact integrable_zero _ _ _
  rw [fanRegion,(positions hn).1,(positions hn).2]
  exact work_integrable d S.water.post S.water.v S.depth S.arrive b i
    (S.water.range S.load) hn hp w.finish

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.after_integral
#print axioms Kasumi.Impact.Film.Release.pair_integral
#print axioms Kasumi.Impact.Film.Release.field_integral
#print axioms Kasumi.Impact.Film.Release.field_work
#print axioms Kasumi.Impact.Film.Release.field_dilation
