import medium_energy
import medium_residual
import medium_interface

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A signed discrepancy belongs only to the numerical account. -/
def discrepancy (S : System H) (q v : H) (y : State H) :=
  invariant S y - energy S (start q v)

theorem signed_account (S : System H) (q v : H) (y : State H) :
    Sweep.Balanced (energy S (start q v)) (energy S y)
      (account y.2.2 (discrepancy S q v y)) := by
  simp only [Sweep.Balanced,account,discrepancy,invariant,heat,Fin.sum_univ_four]
  ring

def Enclosed (S : System H) (x y : State H) (C B : ℝ) :=
  dist x y ≤ B ∧ dist x.2.2 y.2.2 ≤ B ∧
    ∀ p ∈ S.b.region,
      ‖place S.L x.1 p - place S.L y.1 p‖ ≤ C * B ∧
      ‖displ S.L x.2.1 p - displ S.L y.2.1 p‖ ≤ C * B ∧
      ‖grad S.L x.1 p - grad S.L y.1 p‖ ≤ C * B ∧
      ‖grad S.L x.2.1 p - grad S.L y.2.1 p‖ ≤ C * B

variable {S : System H} {C B T R ε δ : ℝ} {q v : H} {K : ℝ≥0} {y d : ℝ → State H}

theorem all_labels (h : Bound S.L S.b.region C) {x y : State H} (hd : dist x y ≤ B) :
    Enclosed S x y C B := by
  refine ⟨hd,?_⟩
  rw [Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff] at hd
  refine ⟨hd.2.2,fun p hp => ?_⟩
  have hq := mul_le_mul_of_nonneg_left hd.1 h.1.le
  have hv := mul_le_mul_of_nonneg_left hd.2.1 h.1.le
  exact ⟨(h.place _ _ hp).trans hq,(h.displ _ _ hp).trans hv,
    (h.grad _ _ hp).trans hq,(h.grad _ _ hp).trans hv⟩

theorem moving_front (S : System H) {x y : State H} {A D : Set Vec}
    (ha : A ⊆ S.b.region) (hd : D ⊆ S.b.region) (hs : Disjoint A D)
    (hx : InjOn (place S.L x.1) S.b.region) (hy : InjOn (place S.L y.1) S.b.region)
    (he : Enclosed S x y C B) {p : Vec}
    (hp : p ∈ frontier (place S.L x.1 '' A) ∩ frontier (place S.L x.1 '' D)) :
    ∃ r ∈ frontier (place S.L y.1 '' A) ∩ frontier (place S.L y.1 '' D), ‖p-r‖ ≤ C*B := by
  rw [disjoint_front S.L S.b.compact hx ha hd hs] at hp
  rw [disjoint_front S.L S.b.compact hy ha hd hs]
  obtain ⟨w,hw,rfl⟩ := hp
  have hw' := closure_minimal ha S.b.compact.isClosed (frontier_subset_closure hw.1)
  exact ⟨_,mem_image_of_mem _ hw,(he.2.2 w hw').1⟩

variable [CompleteSpace H]

theorem certified {U : Set (State H)} (hT : 0 ≤ T) (hr : 0 < R)
    (hb : Bound S.L S.b.region C) (hU : U ⊆ valid S)
    (hl : LipschitzOnWith K (field S) U) (hy : Trial S T y d ε)
    (hs : ∀ t ∈ Icc 0 T, Metric.closedBall (y t) R ⊆ U)
    (hi : dist (start q v) (y 0) ≤ δ) (hε : 0 ≤ ε) (hR : gronwallBound δ K ε T ≤ R) :
    ∃ x, Weak S q v T x ∧ ∀ t ∈ Icc 0 T,
      Enclosed S (x t) (y t) C (gronwallBound δ K ε t) := by
  obtain ⟨x,⟨hx,hd⟩,he⟩ := tube_path hT hr hl (approximate hy) hs hi
    (tube_bound (dist_nonneg.trans hi) hε hR)
  exact ⟨x,weak_iff.mpr ⟨hx,fun s h => ⟨hU (hd s h).1,(hd s h).2⟩⟩,
    fun s h => all_labels hb (he s h)⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.signed_account
#print axioms Kasumi.FreeBoundary.Medium.all_labels
#print axioms Kasumi.FreeBoundary.Medium.moving_front
#print axioms Kasumi.FreeBoundary.Medium.certified
