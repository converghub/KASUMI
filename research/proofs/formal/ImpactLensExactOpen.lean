import ImpactLensExactSurvey

/-! An interior physical realization of every small data vector for the new devices. A single neighbourhood works for every admissible normalized solver history. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

open scoped Topology

def solutionMap (t : Template) (p : ℝ) : Channels →ₗ[ℝ] Channels where
  toFun := solution (embed (geometry t)) p
  map_add' := solution_add _ _
  map_smul' := by
    intro k x
    funext i
    simp only [solution,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      mul_left_comm (decodeRows _ _ _ _) k,←Finset.mul_sum,mul_div_assoc]

theorem heat_solution (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    solutionMap t p (readings h hp r f c v T a b) = physicalChannels (report r f c v T a b) := by
  rw [exposed h f v hp hD hb hT ht]
  change solution (embed (geometry t)) p _ = _
  rw [←shape_modes h,decode _ hp (shape_det h)]

theorem data_solution (c : Arc) (y : Channels) :
    lensDesign c (layout (shape h) hp) (solutionMap t p y) = y := by
  obtain ⟨x,rfl⟩ := (nonsingular (shape h) hp (shape_det h) c).2 y
  change lensDesign _ _ (solution (embed (geometry t)) p _) = _
  rw [←shape_modes h,decode _ hp (shape_det h)]

theorem neighbourhood (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Channels, dist y (readings h hp r f c v T a b) ≤ δ →
      ∃ q g, Alternative r f c v T q g ∧ readings h hp q g c v T a b = y := by
  have hc := (solutionMap t p).continuous_of_finiteDimensional
  have hm := hc.tendsto (readings h hp r f c v T a b)
  rw [heat_solution h f v hp hr.fixed hb hr.start (hr.duration.le.trans (min_le_left _ _))] at hm
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (hm.eventually (physical_interior f v hr hb))
  refine ⟨δ/2,half_pos hδ,fun y hy => ?_⟩
  obtain ⟨q,g,hq,hg⟩ := hd (hy.trans_lt (half_lt_self hδ))
  have hj := hq.admissible
  refine ⟨q,g,hq,?_⟩
  rw [exposed h g v hp hj.fixed hb hj.start (hj.duration.le.trans (min_le_left _ _)),hg,
    data_solution]

def transfer (t : Template) (p T : ℝ) (N : ℕ) (s : ℝ) : Channels →ₗ[ℝ] EightVector where
  toFun := recover t p T N s
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [recover,solution_add,liftHeat,mul_add]
  map_smul' := by
    intro k x
    change liftHeat T N s (solutionMap t p (k • x)) = k • liftHeat T N s (solutionMap t p x)
    rw [map_smul]
    funext i
    fin_cases i <;> simp [liftHeat,mul_left_comm]

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.heat_solution
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.data_solution
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.neighbourhood
