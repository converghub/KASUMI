import CoupledExamples

/-! Superpose two populations on the same space-time region. Each
population retains its own internal exchanges. All cross-population
resistances and exchange coefficients vanish. -/
noncomputable section
namespace Kasumi.Coupled.Union
open Finset
variable {I J : Type}

def block (k : I → I → ℝ) (l : J → J → ℝ) : I ⊕ J → I ⊕ J → ℝ :=
  Sum.elim (fun i => Sum.elim (k i) (fun _ => 0))
    (fun j => Sum.elim (fun _ => 0) (l j))

def join (m : Mixture I) (n : Mixture J) : Mixture (I ⊕ J) where
  phase := Sum.elim m.phase n.phase
  resistance z := block (m.resistance z) (n.resistance z)
  exchange z := block (m.exchange z) (n.exchange z)

theorem law {k : I → I → ℝ} {l : J → J → ℝ} :
    PhaseDrag.Law (block k l) ↔ PhaseDrag.Law k ∧ PhaseDrag.Law l := by
  constructor
  · intro h
    exact ⟨⟨fun i j => h.1 (.inl i) (.inl j),fun i j => h.2 (.inl i) (.inl j)⟩,
      ⟨fun i j => h.1 (.inr i) (.inr j),fun i j => h.2 (.inr i) (.inr j)⟩⟩
  · rintro ⟨a,b⟩
    constructor
    · rintro (i|i) (j|j)
      · exact a.1 _ _
      · rfl
      · rfl
      · exact b.1 _ _
    · rintro (i|i) (j|j)
      · exact a.2 _ _
      · exact le_rfl
      · exact le_rfl
      · exact b.2 _ _

variable [Fintype I] [Fintype J]

theorem left (m : Mixture I) (n : Mixture J) (z : X) (i : I) :
    resistance (join m n) z (.inl i) = resistance m z i ∧
    energySource (join m n) z (.inl i) = energySource m z i ∧
    PhaseDrag.heat (velocities (join m n) z) ((join m n).resistance z) (.inl i) =
      PhaseDrag.heat (velocities m z) (m.resistance z) i := by
  constructor
  · funext x
    simp [resistance,PhaseDrag.force,PhaseDrag.lap,Fintype.sum_sum_type,join,block,velocities]
  · simp [energySource,PhaseDrag.lap,PhaseDrag.sq,PhaseDrag.heat,PhaseDrag.dist2,
      Fintype.sum_sum_type,join,block,velocities]

theorem right (m : Mixture I) (n : Mixture J) (z : X) (i : J) :
    resistance (join m n) z (.inr i) = resistance n z i ∧
    energySource (join m n) z (.inr i) = energySource n z i ∧
    PhaseDrag.heat (velocities (join m n) z) ((join m n).resistance z) (.inr i) =
      PhaseDrag.heat (velocities n z) (n.resistance z) i := by
  constructor
  · funext x
    simp [resistance,PhaseDrag.force,PhaseDrag.lap,Fintype.sum_sum_type,join,block,velocities]
  · simp [energySource,PhaseDrag.lap,PhaseDrag.sq,PhaseDrag.heat,PhaseDrag.dist2,
      Fintype.sum_sum_type,join,block,velocities]

theorem system {m : Mixture I} {n : Mixture J} {z : X} (a : System m z) (b : System n z) :
    System (join m n) z := by
  refine ⟨law.mpr ⟨a.pairs,b.pairs⟩,law.mpr ⟨a.exchange,b.exchange⟩,?_⟩
  rintro (i|i)
  · rw [(left m n z i).1,(left m n z i).2.1]
    exact a.eqs i
  · rw [(right m n z i).1,(right m n z i).2.1]
    exact b.eqs i

theorem independent {m : Mixture I} {n : Mixture J} {z : X} :
    System (join m n) z ↔ System m z ∧ System n z := by
  refine ⟨fun h => ?_,fun h => system h.1 h.2⟩
  obtain ⟨ka,kb⟩ := law.mp h.pairs
  obtain ⟨la,lb⟩ := law.mp h.exchange
  refine ⟨⟨ka,la,fun i => ?_⟩,⟨kb,lb,fun i => ?_⟩⟩
  · rw [←(left m n z i).1,←(left m n z i).2.1]
    exact h.eqs (.inl i)
  · rw [←(right m n z i).1,←(right m n z i).2.1]
    exact h.eqs (.inr i)

theorem comp_add (m : Mixture I) (n : Mixture J) (z : X) :
    compression (join m n) z = compression m z + compression n z := by
  unfold compression
  rw [Fintype.sum_sum_type]
  rfl

theorem drag_add (m : Mixture I) (n : Mixture J) (z : X) :
    drag (join m n) z = drag m z + drag n z := by
  unfold drag
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => (left m n z i).2.2)
    (sum_congr rfl fun i _ => (right m n z i).2.2)

theorem loss_add (m : Mixture I) (n : Mixture J) (b : Bool) (z : X) :
    loss (join m n) b z = loss m b z + loss n b z := by
  unfold loss
  rw [Fintype.sum_sum_type]
  rfl

theorem current_add (m : Mixture I) (n : Mixture J) (k : Slot) (z : X) :
    current (join m n) k z = current m k z + current n k z := by
  unfold current
  rw [Fintype.sum_sum_type]
  rfl

theorem total_add (m : Mixture I) (n : Mixture J) (k : Slot) (z : X) :
    (∑ i, total ((join m n).phase i) k z) =
      (∑ i, total (m.phase i) k z) + ∑ i, total (n.phase i) k z := by
  rw [Fintype.sum_sum_type]
  rfl

theorem momentum_add (m : Mixture I) (n : Mixture J) (a : Axis) (k : Slot) (z : X) :
    (∑ i, momentum ((join m n).phase i) a k z) =
      (∑ i, momentum (m.phase i) a k z) + ∑ i, momentum (n.phase i) a k z := by
  rw [Fintype.sum_sum_type]
  rfl

theorem mass_add (m : Mixture I) (n : Mixture J) (k : Slot) (z : X) :
    (∑ i, mass ((join m n).phase i) k z) =
      (∑ i, mass (m.phase i) k z) + ∑ i, mass (n.phase i) k z := by
  rw [Fintype.sum_sum_type]
  rfl

theorem smooth {m : Mixture I} {n : Mixture J}
    (a : Example.Smooth m) (b : Example.Smooth n) : Example.Smooth (join m n) := by
  refine ⟨fun z => system (a.system z) (b.system z),?_,?_,fun i => ?_⟩
  · rw [funext (comp_add m n)]
    exact a.comp.add b.comp
  · rw [funext (drag_add m n)]
    exact a.heat.add b.heat
  · rw [funext (loss_add m n i)]
    exact (a.viscosity i).add (b.viscosity i)

end Kasumi.Coupled.Union
#print axioms Kasumi.Coupled.Union.law
#print axioms Kasumi.Coupled.Union.left
#print axioms Kasumi.Coupled.Union.right
#print axioms Kasumi.Coupled.Union.system
#print axioms Kasumi.Coupled.Union.independent
#print axioms Kasumi.Coupled.Union.comp_add
#print axioms Kasumi.Coupled.Union.drag_add
#print axioms Kasumi.Coupled.Union.loss_add
#print axioms Kasumi.Coupled.Union.current_add
#print axioms Kasumi.Coupled.Union.total_add
#print axioms Kasumi.Coupled.Union.momentum_add
#print axioms Kasumi.Coupled.Union.mass_add
#print axioms Kasumi.Coupled.Union.smooth
