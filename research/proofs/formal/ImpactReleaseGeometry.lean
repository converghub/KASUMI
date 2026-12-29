import ImpactRelease

/-! A nonempty reflected fan, sandwiched between two ordinary ribbons. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge

variable (d : Setup) {S : Stack} (w : Window S)

def Expanding (S : Stack) := S.water.delta S.load < 0

def upstream : Ribbon := (Ribbon.gas w.gas).join
  (.liquid (path 0 0 S.water.v) (reverseLine S) S.water.post S.water.v) 0 0

def forward (S : Stack) := path S.depth S.arrive (S.water.tip S.load)

def downstream : Ribbon :=
  (Ribbon.liquid (forward S) (aligned S) (S.water.out S.load) S.speed).join (moving w) 0 0

def cell (S : Stack) (b i : Bool) : Row :=
  .cell (reverseLine S) (forward S) (branch d S.water.post S.water.v S.depth S.arrive b i)

def after (b i : Bool) :=
  ((sheet d b i (upstream w)).join (cell d S b i) 0 0).join (sheet d b i (downstream w)) 0 0

theorem before_valid (hn : Expanding S) : Valid d S.arrive w.finish (upstream w) := by
  refine ⟨gas_valid d w S.time_pos.le le_rfl,w.before_return (ne_of_lt hn),fun b i =>
    ⟨w.gas_ends.2.1,?_⟩⟩
  change OnFace S.arrive w.gas.east w.gas.last (wet d S.water.post S.water.v b i) 0 0
  rw [w.gas_ends.2.1,w.gas_ends.2.2.2]
  exact fun z _ _ => (passing_joint d S b i z).1

theorem ahead_valid (h : S.Oriented) : Valid d S.arrive w.finish (downstream w) :=
  ⟨paths_ordered (S.water.rear_order S.load).2.le le_rfl,moving_valid d w h,
    fun b i => ⟨rfl,fun z _ _ => (driving_joint d S b i h z).1⟩⟩

theorem positions (hn : Expanding S) :
    reverseLine S = left S.water.post S.water.v S.depth S.arrive ∧
    forward S = right S.water.post S.water.v S.depth S.arrive (S.water.delta S.load) := by
  unfold Expanding at hn
  rw [reverseLine,S.water.rear_fan S.load hn,forward,Incident.tip,if_pos hn]
  exact ⟨rfl,rfl⟩

theorem ends_equal (hn : Expanding S) (b i : Bool) :
    wet d (S.water.out S.load) S.speed b i =
      tail d S.water.post S.water.v b i (S.water.delta S.load) (S.water.range S.load) := by
  unfold Expanding at hn
  rw [Stack.speed,S.water.speed_fan S.load (le_of_lt hn),Incident.out,dif_pos hn]
  rfl

theorem continuous_time (b i : Bool) (j : Channel) (φ : Scalar) :
    (sheet d b i (crossing w)).sectionAt j φ S.arrive =
      (after d w b i).sectionAt j φ S.arrive := by
  simp only [after,cell,upstream,downstream,reverseLine,forward,crossing,moving,travel,support,
    sheet,aligned,Row.sectionAt,Row.volume,still_pos,path_start,path_pos,zero_add,sub_zero,
    S.timing,sub_self,mul_zero,add_zero,slice_zero]

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.before_valid
#print axioms Kasumi.Impact.Film.Release.ahead_valid
#print axioms Kasumi.Impact.Film.Release.positions
#print axioms Kasumi.Impact.Film.Release.ends_equal
#print axioms Kasumi.Impact.Film.Release.continuous_time
