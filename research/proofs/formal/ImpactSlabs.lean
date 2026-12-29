import ImpactFilm

/-! Existence of every cell and checks at each moving interface. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge

variable (d : Setup) {S : Stack} (w : Window S)

theorem gas_valid {a e : ℝ} (ha : 0 ≤ a) (he : e ≤ w.finish) :
    Valid d a e (.gas w.gas) := by
  refine ⟨w.gas_valid ha he,uniform_track _ _ _ _ _ _ _,?_⟩
  rw [w.gas_ends.2.2.1,w.gas_ends.2.2.2]
  exact ⟨(S.gas.before_smooth S.gasSignal 0 0 S.gas_signal).flux,
    (S.gas.after_smooth S.liquid.load S.gasSignal 0 0 S.gas_signal).flux⟩

theorem initial_valid : Valid d w.start 0 (.gas (initialGas w)) := by
  have hl := S.gas.before_smooth S.gasSignal 0 0 S.gas_signal
  have hr := S.gas.incoming_smooth S.f 0 0 S.smooth_f
  refine ⟨?_,⟨uniform_branch _ _ _ _ _,uniform_branch _ _ _ _ _⟩,hl.flux,hr.flux⟩
  exact ⟨hl.panel w.incoming.1,hr.panel w.incoming.2,rfl,fun _ _ hz =>
    (S.gas.prograde S.f 0 0 hz).1⟩

theorem support_valid (a e : ℝ) : Valid d a e (support w) :=
  ⟨fun _ _ => by rw [still_pos,still_pos]; exact w.right_gt.le,S.solid.speed⟩

theorem waiting_valid : Valid d w.start 0 (waiting w) := by
  have ho : Ordered w.start 0 (still 0) (still S.depth) :=
    fun _ _ => by rw [still_pos,still_pos]; exact S.deep.le
  exact ⟨initial_valid d w,⟨ho,support_valid d w _ _,fun b i =>
    ⟨rfl,fun z _ _ => (rest_joint d S b i z).1⟩⟩,fun b i =>
    ⟨rfl,fun z _ _ => (air_joint d S b i z).1⟩⟩

theorem travel_valid (S : Stack) : Valid d 0 S.arrive (travel S) := by
  obtain ⟨l,r⟩ := Window.front (S := S)
  exact ⟨l,r,fun b i => ⟨rfl,fun z _ _ => wet_right d S.liquid S.water.strong b i z⟩⟩

theorem crossing_valid : Valid d 0 S.arrive (crossing w) := by
  refine ⟨⟨gas_valid d w le_rfl w.late.le,travel_valid d S,fun b i =>
    ⟨w.gas_ends.2.1,?_⟩⟩,support_valid d w _ _,fun b i =>
    ⟨rfl,fun z _ _ => (rest_joint d S b i z).1⟩⟩
  change OnFace 0 w.gas.east w.gas.last (wet d S.water.post S.water.v b i) 0 0
  rw [w.gas_ends.2.1,w.gas_ends.2.2.2]
  exact fun z _ _ => (passing_joint d S b i z).1

theorem moving_valid (h : S.Oriented) : Valid d S.arrive w.finish (moving w) :=
  ⟨⟨paths_ordered h.le le_rfl,h⟩,⟨w.wave,S.solid.speed⟩,fun b _ =>
    ⟨rfl,fun z _ _ => plate_wave d S b h z⟩⟩

theorem return_valid (h : Nonexpanding S) : Valid d S.arrive w.finish (returnFlow S) := by
  rw [returnFlow]
  split
  · rename_i e
    exact w.quiet e
  rename_i e
  have hp := lt_of_le_of_ne h (Ne.symm e)
  have k := S.water.rear_order S.load
  refine ⟨w.before_return e,paths_ordered (k.1.trans k.2.le) le_rfl,
    fun b i => ⟨rfl,fun z _ _ => returning d S b i hp z⟩⟩

theorem return_ends (S : Stack) (b i : Bool) :
    (sheet d b i (returnFlow S)).west = path 0 0 S.water.v ∧
    (sheet d b i (returnFlow S)).east = aligned S ∧
    (sheet d b i (returnFlow S)).first = wet d S.water.post S.water.v b i ∧
    (sheet d b i (returnFlow S)).last = wet d (S.water.out S.load) S.speed b i := by
  rw [returnFlow]
  split
  · rename_i e
    rw [unchanged S e,S.speed_match e]
    exact ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem coupled_valid (h : S.Oriented) (hn : Nonexpanding S) :
    Valid d S.arrive w.finish (coupled w) := by
  refine ⟨⟨gas_valid d w S.time_pos.le le_rfl,return_valid d w hn,fun b i =>
    ⟨w.gas_ends.2.1.trans (return_ends d S b i).1.symm,?_⟩⟩,moving_valid d w h,
    fun b i => ⟨(return_ends d S b i).2.1,?_⟩⟩
  · change OnFace S.arrive w.gas.east w.gas.last (sheet d b i (returnFlow S)).first 0 0
    rw [w.gas_ends.2.1,w.gas_ends.2.2.2,(return_ends d S b i).2.2.1]
    exact fun z _ _ => (passing_joint d S b i z).1
  change OnFace S.arrive (sheet d b i (returnFlow S)).east
    (sheet d b i (returnFlow S)).last (plate d S.solid S.speed b) 0 0
  rw [(return_ends d S b i).2.1,(return_ends d S b i).2.2.2]
  exact fun z _ _ => (driving_joint d S b i h z).1

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.gas_valid
#print axioms Kasumi.Impact.Film.initial_valid
#print axioms Kasumi.Impact.Film.support_valid
#print axioms Kasumi.Impact.Film.waiting_valid
#print axioms Kasumi.Impact.Film.travel_valid
#print axioms Kasumi.Impact.Film.crossing_valid
#print axioms Kasumi.Impact.Film.moving_valid
#print axioms Kasumi.Impact.Film.return_valid
#print axioms Kasumi.Impact.Film.return_ends
#print axioms Kasumi.Impact.Film.coupled_valid
