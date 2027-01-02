import medium_tail_wedge
import medium_tail_compact
import medium_tail_energy
import medium_tail_modes
import medium_tail_readings

/-! Existence for the original pressure on controlled geometries, and
simultaneous convergence of the fields and rates on every finite interval.
For regular intervals without a level condition use galerkin_limit directly.
The a posteriori theorem spatial_bound does not need an exact trajectory. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material Set Global
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def BalancedAt (S : System H) (q v : H) (z : State H) : Prop :=
  Sweep.Balanced (energy S (start q v)) (energy S z) (account z.2.2 0) ∧
    Sweep.Nonnegative (account z.2.2 0)

theorem spatial_result {S : System H} {q : H} (h : LevelControl S.L S.b)
    (hq : q ∈ Good S.L S.b.region) (v : H) :
    ∃ y C, Bound S.L S.b.region C ∧
      (∀ T : ℝ, 0 ≤ T → Weak S q v T y) ∧
      (∀ T z, Weak S q v T z → EqOn y z (Icc 0 T)) ∧
      ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
        ∃ F : Set H, F.Finite ∧ q ∈ F ∧ v ∈ F ∧
        ∀ (V : Submodule ℝ H) [FiniteDimensional ℝ V], F ⊆ (V : Set H) →
          ∃ x, Galerkin S V q v T x ∧ (∀ z, Galerkin S V q v T z → EqOn x z (Icc 0 T)) ∧
          ∀ t ∈ Icc 0 T, Enclosed S (x t) (y t) C ε ∧
            dist (deriv x t) (deriv y t) ≤ ε ∧
            BalancedAt S q v (x t) ∧ BalancedAt S q v (y t) ∧
            (InvertibleOnGood S.L S.b → FrontMatch S (x t) (y t) (C*ε)) := by
  obtain ⟨y,hy⟩ := level_path (S:=S) h hq v
  obtain ⟨C,hC⟩ := bound_exists S.L S.b.compact
  refine ⟨y,C,hC,hy,fun T z hz t ht => Medium.unique (hy T (ht.1.trans ht.2)) hz ht,
    fun T hT ε hε => ?_⟩
  obtain ⟨F,hF,hq',hv,ha⟩ := galerkin_limit hT (hy T hT) hε
  refine ⟨F,hF,hq',hv,fun V _ hw => ?_⟩
  obtain ⟨x,hx,hu,he⟩ := ha V hw
  refine ⟨x,hx,hu,fun t ht => ?_⟩
  have hd := all_labels (S:=S) hC (he t ht).1
  exact ⟨hd,(he t ht).2,finite_ledger hx ht,ledger (hy T hT) ht,fun hinv =>
    match_fronts hinv (hx.2 t ht).1 ((hy T hT).2 t ht).1 hd⟩

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.spatial_result
