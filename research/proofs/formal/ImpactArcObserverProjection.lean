import ImpactArcObserverClosure

/-! Push a rate interval through the moving volume ledger. Limits preserve sharp error bounds while the exact attainable set keeps its open ends. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

open Control Film
variable {I : Type} [Fintype I] {E : Experiment I}
variable (U : Region E) (D α β τ σ : ℝ) {W Y : Set ℝ}

def project (W : Set ℝ) :=
  {m | ∃ q ∈ W, ∃ u t : ℝ, |u| ≤ τ ∧ |t| ≤ σ ∧ entries U D (α + β*q) u t = m}

theorem inclusion (h : W ⊆ Y) : project U D α β τ σ W ⊆ project U D α β τ σ Y := by
  rintro _ ⟨q,hq,u,t,hu,ht,rfl⟩
  exact ⟨q,h hq,u,t,hu,ht,rfl⟩

theorem project_closed :
    project U D α β τ σ (closure W) ⊆ closure (project U D α β τ σ W) := by
  rintro _ ⟨q,hq,u,t,hu,ht,rfl⟩
  let m := fun q : ℝ => entries U D (α + β*q) u t
  have h : Continuous m := by
    apply continuous_pi
    intro i
    change Continuous (fun q : ℝ => Calorimetry.entries U D (α + β*q) u t i)
    have hq : Continuous (fun q : ℝ => α + β*q) :=
      continuous_const.add (continuous_const.mul continuous_id)
    fin_cases i
    · exact hq
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    exact continuous_const.sub hq
  have hs : m '' W ⊆ project U D α β τ σ W := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,u,t,hu,ht,rfl⟩
  exact closure_mono hs (image_closure_subset_closure_image h ⟨q,hq,rfl⟩)

theorem project_weights (w : Table) (a b : ℝ) :
    Calorimetry.covers (project U D α β τ σ W) w a b ↔
      Calorimetry.covers (project U D α β τ σ (closure W)) w a b := by
  constructor
  · intro ht
    have hc : IsClosed {m : Table | |a - w ⬝ᵥ m| ≤ b} := by
      apply isClosed_le _ continuous_const
      unfold dotProduct
      fun_prop
    have hs : project U D α β τ σ W ⊆ {m : Table | |a - w ⬝ᵥ m| ≤ b} :=
      fun _ hm => ht _ hm
    exact fun _ hm => closure_minimal hs hc (project_closed U D α β τ σ hm)
  exact fun h _ hm => h _ (inclusion U D α β τ σ subset_closure hm)

theorem project_sup (y : Table) (b : ℝ) :
    encloses (project U D α β τ σ W) y b ↔
      encloses (project U D α β τ σ (closure W)) y b := by
  have hh (i : Fin 9) := project_weights U D α β τ σ (W := W) (Pi.single i 1) (y i) b
  simp only [Calorimetry.covers,single_dotProduct,one_mul] at hh
  exact ⟨fun h x hx i => (hh i).mp (fun t ht => h t ht i) x hx,
    fun h x hx i => (hh i).mpr (fun t ht => h t ht i) x hx⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.inclusion
#print axioms Kasumi.Impact.Atlas.ArcObserver.project_closed
#print axioms Kasumi.Impact.Atlas.ArcObserver.project_weights
#print axioms Kasumi.Impact.Atlas.ArcObserver.project_sup
