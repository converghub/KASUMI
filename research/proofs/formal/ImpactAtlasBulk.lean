import ImpactAtlasDefect
import ImpactPiolaJump
import ImpactInterfaceCore
import Mathlib.Tactic.DeriveCountable

/-! Each constituent carries the physical conservation laws. Only solids
carry the Eulerian deformation currents. A fluid's optional deformation label
remains passive in the classical kinematics. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Flow
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

inductive Qty where
  | mass
  | impulse (j : Axis)
  | energy
  | column (k : Axis)
  | strain (j k : Axis)
  | caloric
  deriving Countable

variable {I : Type} [Fintype I]

abbrev State (I : Type) := Mixture I
abbrev Mesh (I : Type) := Patch (State I)
abbrev Face (I : Type) := Edge (State I)

def solidOnly (b : Body) (C : Current) : Current :=
  if b.solid then C else 0

def row (b : Body) : Qty → Current
  | .mass => mass b
  | .impulse j => momentum b j
  | .energy => total b
  | .column k => solidOnly b (Piola.column b k)
  | .strain j k => solidOnly b (Piola.evolution b j k)
  | .caloric => thermal b

def flux (i : I) (q : Qty) (m : State I) := row (m.phase i) q

def production (b : Body) (f : Vec) (s : ℝ) (x : X) : Qty → ℝ
  | .mass => 0
  | .impulse j => -f j
  | .energy => s
  | .column _ => 0
  | .strain _ _ => 0
  | .caloric => reversible b x + viscosity b x + s + ∑ j, f j * b.v x j

def source (i : I) (q : Qty) (m : State I) (x : X) :=
  production (m.phase i) (resistance m x i) (energySource m x i) x q

structure Constitutive (b : Body) (x : X) : Prop extends Regular b x where
  density : 0 < b.ρ x
  shear : 0 ≤ b.μ x
  volume : 0 ≤ b.ζ x
  passive : b.solid = false → ∀ j k, advect b x j k =
    b.ρ x * stretch (grad b x) (b.F x) j k

def Solenoidal (b : Body) (x : X) :=
  b.solid = true → ∀ k, divergence (Piola.column b k) x = 0

structure Admissible (m : State I) (x : X) : Prop where
  pairs : PhaseDrag.Law (m.resistance x)
  exchange : PhaseDrag.Law (m.exchange x)
  material : ∀ i, Constitutive (m.phase i) x

def Interior (m : State I) (x : X) :=
  System m x ∧ ∀ i, Solenoidal (m.phase i) x

variable {b : Body} {x : X} {f : Vec} {s : ℝ} {m : State I}

theorem zero_divergence (x : X) : divergence 0 x = 0 := by simp [divergence,dx]

theorem rates (h : Equations b x f s) (ht : Solenoidal b x) :
    ∀ q, divergence (row b q) x = production b f s x q := by
  intro q
  cases q with
  | mass => exact h.continuity
  | impulse j => exact h.impulse j
  | energy => exact h.energy
  | column k =>
    rw [row,solidOnly,production]
    split
    · exact ht (by assumption) k
    exact zero_divergence x
  | strain j k =>
    rw [row,solidOnly,production]
    split
    · exact Piola.conservative h k (ht (by assumption) k) j
    exact zero_divergence x
  | caloric => exact (exact_rate h).1

theorem rates_iff (hb : Constitutive b x) :
    (∀ q, divergence (row b q) x = production b f s x q) ↔
      Equations b x f s ∧ Solenoidal b x := by
  refine ⟨fun h => ?_,fun h => rates h.1 h.2⟩
  have hc : Solenoidal b x := fun he k => by
    simpa only [row,solidOnly,he,if_true,production] using h (.column k)
  refine ⟨⟨hb.toRegular,hb.density,hb.shear,hb.volume,h .mass,
    fun j => h (.impulse j),h .energy,?_⟩,hc⟩
  intro j k
  cases he : b.solid with
  | false => exact hb.passive he j k
  | true =>
    apply (Piola.kinematics_iff hb.toRegular (h .mass) k (hc he k) j).mp
    simpa only [row,solidOnly,he,if_true,production] using h (.strain j k)

theorem local_rate (h : Interior m x) (i : I) (q : Qty) :
    density (flux i q) m x = source i q m x :=
  rates (h.1.eqs i) (h.2 i) q

theorem interior_iff (ha : Admissible m x) :
    (∀ i q, density (flux i q) m x = source i q m x) ↔ Interior m x := by
  refine ⟨fun h => ?_,local_rate⟩
  have k (i : I) := (rates_iff (f := resistance m x i) (s := energySource m x i)
    (ha.material i)).mp (h i)
  exact ⟨⟨ha.pairs,ha.exchange,fun i => (k i).1⟩,fun i => (k i).2⟩

end Kasumi.Impact.Atlas.Flow
#print axioms Kasumi.Impact.Atlas.Flow.zero_divergence
#print axioms Kasumi.Impact.Atlas.Flow.rates
#print axioms Kasumi.Impact.Atlas.Flow.rates_iff
#print axioms Kasumi.Impact.Atlas.Flow.local_rate
#print axioms Kasumi.Impact.Atlas.Flow.interior_iff
