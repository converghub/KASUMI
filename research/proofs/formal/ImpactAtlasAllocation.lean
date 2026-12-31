import ImpactAtlasLedger
import ImpactError

/-! A residual of the reconstructed continuum is kept separate from all eight allocations. The temporal and iteration channels use identical spatial and boundary rules. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Control
open Coupled MeasureTheory Set Filter
open scoped Topology

open CompareFV FaceHeat Film

variable {C F P A : Type*} [Fintype C] [Fintype F] [Fintype P] [Fintype A]
  {g : P → StiffPhase.EOS} {M : Scheme C F P A} {q : ℝ → FaceHeat.State C P A}
  {t : ℕ → ℝ} {v z : ℕ → FaceHeat.State C P A} {N : ℕ} {a b : ℝ}

theorem signed (m : Balance.Ledger) (ht : a ≤ b) (h : Trial g M q t v z N a b) :
    let x := Balance.allocation M q t v z N a b m
    (∑ i, x i) + gap m = Balance.reading z N m ∧
    x 5 = FaceHeat.internal (q b) - FaceHeat.internal (z 0) - (m.last - m.first) ∧
    x 6 = FaceHeat.internal (v N) - FaceHeat.internal (q b) ∧
    x 7 = FaceHeat.internal (z N) - FaceHeat.internal (v N) ∧
    (x 7 = CompareFV.defect M t z N ↔ FiveTerms.drift M t v z N = 0) := by
  intro x
  have hs := continuous_time ht h.semi
  have hv : increment v N = FiveTerms.resolvedHeat M t v N := integrated h.converged h.complete
  have hd : FiveTerms.drift M t v z N + CompareFV.defect M t z N =
      increment z N-increment v N := by
    rw [sum_path h.stopped,hv,FiveTerms.drift,FiveTerms.resolvedHeat]
    ring
  have i : x 5 = FaceHeat.internal (q b) - FaceHeat.internal (z 0) - (m.last - m.first) := by
    change semivalue M q a b - _ = _
    rw [hs,h.initial.2]
    rfl
  have j : x 6 = FaceHeat.internal (v N) - FaceHeat.internal (q b) := by
    change FiveTerms.resolvedHeat M t v N - semivalue M q a b = _
    rw [←hv,hs,increment,h.initial.1]
    ring
  have k : x 7 = FaceHeat.internal (z N) - FaceHeat.internal (v N) := by
    change FiveTerms.drift M t v z N + CompareFV.defect M t z N = _
    rw [hd,increment,increment,h.initial.1,h.initial.2]
    ring
  refine ⟨?_,i,j,k,add_eq_right⟩
  rw [Fin.sum_univ_eight,i,j,k]
  change total m + _ + _ + _ + gap m = _
  rw [Balance.reading,Balance.book,Slab.Book.net,increment,gap]
  dsimp only
  ring

end Kasumi.Impact.Atlas.Control
#print axioms Kasumi.Impact.Atlas.Control.signed
