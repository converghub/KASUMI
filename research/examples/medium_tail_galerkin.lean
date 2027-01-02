import medium_tail_limit
import medium_tail_curve

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open Global
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {S : System H} {q v : H} {T : ℝ} {x y : ℝ → State H}

/-- Finite material test equations, with the full book and initial data. -/
def Galerkin (S : System H) (V : Submodule ℝ H) (q v : H) (T : ℝ) (x : ℝ → State H) :=
  x 0 = start q v ∧ ∀ t ∈ Icc 0 T,
    x t ∈ valid S ∧ (x t).1 ∈ V ∧ (x t).2.1 ∈ V ∧
    HasDerivAt (fun s => (x s).1) (x t).2.1 t ∧
    (∃ a ∈ V, HasDerivAt (fun s => (x s).2.1) a t ∧ ∀ w ∈ V,
      bilinear S.inertia a w + work S.L S.b (x t).1 w =
        ⟪applied S (x t).2.1 (x t).2.2,w⟫) ∧
    HasDerivAt (fun s => (x s).2.2) (changes S (x t).2.1 (x t).2.2) t

variable [CompleteSpace H] {V : Submodule ℝ H} [FiniteDimensional ℝ V]

theorem finite_path (hx : Galerkin S V q v T x) :
    Path (reduced S V) (valid S) (start q v) T x := by
  refine ⟨hx.1,fun t ht => ?_⟩
  obtain ⟨hg,_,_,hq,⟨a,ha,hv,hw⟩,hz⟩ := hx.2 t ht
  have he : a = ritz S V (acceleration S (x t)) := by
    apply ritz_unique S V ha
    intro w h
    exact add_right_cancel ((hw w h).trans ((acceleration_iff S _ hg _).mpr rfl w).symm)
  exact ⟨hg,hq.prodMk ((hv.congr_deriv he).prodMk hz)⟩

theorem test_equations (hq : q ∈ V) (hv : v ∈ V)
    (hx : Path (reduced S V) (valid S) (start q v) T x) : Galerkin S V q v T x := by
  have hvel : ∀ t ∈ Icc 0 T, (x t).2.1 ∈ V :=
    curve_mem (x:=fun t => (x t).2.1) (d:=fun t => ritz S V (acceleration S (x t)))
      (by dsimp only; rw [hx.1]; exact hv) (fun t ht => first_rate (second_rate (hx.2 t ht).2))
      (fun _ _ => ritz_mem S V _)
  have hpos : ∀ t ∈ Icc 0 T, (x t).1 ∈ V :=
    curve_mem (x:=fun t => (x t).1) (d:=fun t => (x t).2.1)
      (by dsimp only; rw [hx.1]; exact hq) (fun t ht => first_rate (hx.2 t ht).2) hvel
  refine ⟨hx.1,fun t ht => ?_⟩
  obtain ⟨hg,hd⟩ := hx.2 t ht
  refine ⟨hg,hpos t ht,hvel t ht,first_rate hd,
    ⟨_,ritz_mem S V _,first_rate (second_rate hd),?_⟩,second_rate (second_rate hd)⟩
  intro w hw
  rw [ritz_test S V _ hw]
  exact (acceleration_iff S _ hg _).mpr rfl w

theorem finite_unique (hx : Galerkin S V q v T x) (hy : Galerkin S V q v T y) :
    EqOn x y (Icc 0 T) := by
  apply path_unique _ (finite_path hx) (finite_path hy)
  intro z hz
  obtain ⟨K,U,hu,hl⟩ := field_lip S _ hz
  exact ⟨_,U,hu,reduced_lip hl V⟩

omit [FiniteDimensional ℝ V] in
theorem galerkin_limit (hT : 0 ≤ T) (hy : Weak S q v T y) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Set H, F.Finite ∧ q ∈ F ∧ v ∈ F ∧
      ∀ (W : Submodule ℝ H) [FiniteDimensional ℝ W], F ⊆ (W : Set H) →
        ∃ x, Galerkin S W q v T x ∧ (∀ z, Galerkin S W q v T z → EqOn x z (Icc 0 T)) ∧
          ∀ t ∈ Icc 0 T, dist (x t) (y t) ≤ ε ∧ dist (deriv x t) (deriv y t) ≤ ε := by
  obtain ⟨F,hF,hq,hv,hl⟩ := reduced_limit hT hy hε
  refine ⟨F,hF,hq,hv,fun W _ hw => ?_⟩
  obtain ⟨x,hx,he⟩ := hl W hw
  have hg := test_equations (hw hq) (hw hv) hx
  refine ⟨x,hg,fun _ => finite_unique hg,fun t ht => ?_⟩
  rw [(hx.2 t ht).2.deriv,((weak_iff.mp hy).2 t ht).2.deriv]
  exact he t ht

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.finite_path
#print axioms Kasumi.FreeBoundary.Medium.Tail.test_equations
#print axioms Kasumi.FreeBoundary.Medium.Tail.finite_unique
#print axioms Kasumi.FreeBoundary.Medium.Tail.galerkin_limit
