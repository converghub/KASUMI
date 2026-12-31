import ImpactMovingMeasure

/-! A graph with spatial normal coordinate retains its chart after a
constant change of frame. Its parameters undergo a shear in two spatial
coordinates. We leave graphs using the time slot unchanged, and impose
the spatial condition whenever a geometric identity requires it. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Set

def transverseVelocity (c : Vec) (n : Slot) : Fin 2 → ℝ :=
  Fin.cases 0 (fun i j => c (i.succAbove j)) n

def chart (c : Vec) (n : Slot) : Vec → Vec :=
  shear (transverseVelocity c n)

variable (c : Vec) (n : Slot)

theorem chart_time (y : Vec) : chart c n y 0 = y 0 := by simp [chart,shear]

theorem chart_zero (y : Vec) : chart 0 n y = y := by
  funext k
  cases k using Fin.cases
  · exact chart_time _ _ _
  cases n using Fin.cases <;> simp [chart,shear,transverseVelocity]

theorem chart_add (d : Vec) (y : Vec) : chart c n (chart d n y) = chart (c+d) n y := by
  funext k
  cases k using Fin.cases
  · simp only [chart_time]
  cases n using Fin.cases <;>
    simp [chart,shear,transverseVelocity]
  ring

theorem chart_cancel (y : Vec) : chart (-c) n (chart c n y) = y := by
  rw [chart_add,neg_add_cancel,chart_zero]

theorem chart_neg (y : Vec) : chart c n (chart (-c) n y) = y := by
  rw [chart_add,add_neg_cancel,chart_zero]

theorem chart_smooth : ContDiff ℝ 1 (chart c n) :=
  contDiff_pi.mpr fun k => (contDiff_apply ℝ ℝ k).sub
    (contDiff_const.mul (contDiff_apply ℝ ℝ 0))

theorem chart_volume : MeasurePreserving (chart c n) :=
  shear_volume (transverseVelocity c n)

theorem chart_embedding : MeasurableEmbedding (chart c n) :=
  (chart_smooth c n).continuous.measurableEmbedding
    (Function.LeftInverse.injective (g := chart (-c) n) (chart_cancel c n))

theorem chart_integral (f : Vec → ℝ) :
    (∫ y, f (chart c n y)) = ∫ y, f y :=
  (chart_volume c n).integral_comp (chart_embedding c n) f

def graph (c : Vec) (g : Graph) : Graph :=
  ⟨g.n,fun y => g.height (chart c g.n y) + Fin.cases 0 c g.n * y 0,
    (g.smooth.comp (chart_smooth c g.n)).add (contDiff_const.mul (contDiff_apply ℝ ℝ 0))⟩

theorem graph_n (g : Graph) : (graph c g).n = g.n := rfl

theorem graph_zero (g : Graph) : graph 0 g = g := by
  have h (k : Slot) : (Fin.cases 0 (0 : Vec) k : ℝ) = 0 := by cases k using Fin.cases <;> rfl
  simp only [graph,chart_zero,h,zero_mul,add_zero]

theorem graph_add (d : Vec) (g : Graph) : graph d (graph c g) = graph (c+d) g := by
  have h (k : Slot) : (Fin.cases 0 (c+d) k : ℝ) = (Fin.cases 0 c k : ℝ) + (Fin.cases 0 d k : ℝ) := by
    cases k using Fin.cases
    · simp
    rfl
  simp only [graph,chart_add,chart_time,h,add_mul,add_assoc]

theorem graph_cancel (g : Graph) : graph (-c) (graph c g) = g := by
  rw [graph_add,add_neg_cancel,graph_zero]

variable {n} {g : Graph}

theorem project_time (hn : n ≠ 0) (x : X) : project n x 0 = x 0 := by
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq.mpr hn
  simp only [project,Fin.succ_succAbove_zero]

theorem chart_project (hn : n ≠ 0) (x : X) :
    chart c n (project n x) = project n (pull c x) := by
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq.mpr hn
  funext j
  cases j using Fin.cases
  · simp only [chart_time,project,Fin.succ_succAbove_zero,pull_time]
  simp only [chart,shear,transverseVelocity,project,Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ,Fin.cases_succ,pull_space]

theorem level_graph (hg : g.n ≠ 0) : level (graph c g) = level g ∘ pull c := by
  funext x
  simp only [level,graph,chart_project c hg,project_time hg,Function.comp_apply]
  rw [pull]
  ring

theorem side_graph (hg : g.n ≠ 0) (s : ℝ) :
    side (graph c g) s = pull c ⁻¹' side g s := by
  rw [side,level_graph c hg]
  rfl

theorem face_graph (hg : g.n ≠ 0) (y : Vec) :
    pull c (face (graph c g) y) = face g (chart c g.n y) := by
  have h : project g.n (pull c (face (graph c g) y)) = chart c g.n y := by
    rw [←chart_project c hg]
    exact congrArg (chart c g.n) (project_ins g.n _ y)
  funext k
  by_cases hk : k = g.n
  · subst k
    have e := level_face (graph c g) y
    rw [level_graph c hg,Function.comp_apply,level,h,sub_eq_zero] at e
    exact e.trans (ins_self _ _ _).symm
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hk
  exact (congrFun h j).trans (ins_other g.n _ _ j).symm

theorem look_graph {q : Graph} (hg : g.n ≠ 0) (hq : q.n ≠ 0) (s : ℝ) (y : Vec) :
    look (graph c g) (graph c q) s y = look g q s (chart c g.n y) := by
  obtain ⟨i,hi⟩ := Fin.exists_succ_eq.mpr hg
  simp only [look,level_graph c hq,graph_n,←hi,dx_space,Function.comp_apply,face_graph c hg]

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.chart_time
#print axioms Kasumi.Impact.Atlas.Boost.chart_zero
#print axioms Kasumi.Impact.Atlas.Boost.chart_add
#print axioms Kasumi.Impact.Atlas.Boost.chart_cancel
#print axioms Kasumi.Impact.Atlas.Boost.chart_neg
#print axioms Kasumi.Impact.Atlas.Boost.chart_smooth
#print axioms Kasumi.Impact.Atlas.Boost.chart_volume
#print axioms Kasumi.Impact.Atlas.Boost.chart_embedding
#print axioms Kasumi.Impact.Atlas.Boost.chart_integral
#print axioms Kasumi.Impact.Atlas.Boost.graph_n
#print axioms Kasumi.Impact.Atlas.Boost.graph_zero
#print axioms Kasumi.Impact.Atlas.Boost.graph_add
#print axioms Kasumi.Impact.Atlas.Boost.graph_cancel
#print axioms Kasumi.Impact.Atlas.Boost.project_time
#print axioms Kasumi.Impact.Atlas.Boost.chart_project
#print axioms Kasumi.Impact.Atlas.Boost.level_graph
#print axioms Kasumi.Impact.Atlas.Boost.side_graph
#print axioms Kasumi.Impact.Atlas.Boost.face_graph
#print axioms Kasumi.Impact.Atlas.Boost.look_graph
