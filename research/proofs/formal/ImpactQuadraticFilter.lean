import ImpactQuadraticRoots

/-! All-row feasibility and a three-row determinant obstruction filter the root list. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}


def clear (Z : ι → Row) (u : ℝ) (r : Quote) :=
  Price.Checks (fun i => gx (Z i) r) (fun i => gy (Z i) r) (fun i => eval (Z i) u r)

theorem strict_clear (ht : 0 ≤ t) (hz : Curvature t Z) (h : Strict Z u) :
    clear Z u r := by
  obtain ⟨s,hs⟩ := h
  apply Price.checks_of_prices (P := s.1-r.1) (T := s.2-r.2)
  intro i
  have hk := (mul_nonneg ht (abs_nonneg _)).trans (hz i)
  have hq := mul_nonneg (div_nonneg hk (show (0 : ℝ) ≤ 2 by norm_num)) (norm_nonneg (s-r))
  have hp := hs i
  rw [expansion (Z i) u u r] at hp
  linarith

theorem boundary_fails [Finite ι] (h : Boundary Z u r) :
    ¬ clear Z u r := by
  letI := Fintype.ofFinite ι
  obtain ⟨p,ha,hb⟩ := blocked h
  exact fun h' => (not_lt.mpr hb) ((Price.checks_iff _ _ _).mp h' p ha)

abbrev Triple (ι : Type*) := ι × ι × ι
def sample (p : Triple ι) : Fin 3 → ι := ![p.1,p.2.1,p.2.2]

def gradient (Z : ι → Row) (p : Triple ι) := path (Z p.1) (Z p.2.1) (Z p.2.2)
def test (Z : ι → Row) (p : Triple ι) (u : ℝ) :=
  Feasible Z u (gradient Z p u) ∧ ¬ clear (Z ∘ sample p) u (gradient Z p u)

theorem test_correct (ht : 0 ≤ t) (hz : Curvature t Z)
    {p : Triple ι} (h : test Z p u) : Boundary Z u (gradient Z p u) := by
  refine ⟨h.1,fun hs => h.2 (strict_clear ht (fun i => hz (sample p i)) ?_)⟩
  obtain ⟨s,he⟩ := hs
  exact ⟨s,fun i => he (sample p i)⟩

theorem small_obstruction (ht : 0 ≤ t) (hz : Curvature t Z)
    (h : Stationary Z u r w) :
    ¬ clear (Z ∘ sample (w.i,w.j,w.k)) u r := by
  let f := sample (w.i,w.j,w.k)
  have hh : Stationary (Z ∘ f) u r ⟨0,1,2,w.a,w.b,w.c⟩ :=
    ⟨fun i => h.feasible (f i),h.ha,h.hb,h.hc,h.ei,h.ej,h.ek,h.hx,h.hy⟩
  exact boundary_fails ((exact_test ht (fun i => hz (f i))).mpr ⟨_,hh⟩)

theorem test_complete [Finite ι] (ht : 0 < t) (hz : Curvature t Z)
    (ha : Strict Z v) (h : Boundary Z u r) :
    ∃ p : Triple ι, u ∈ candidates (Z p.1) (Z p.2.1) (Z p.2.2) ∧
      test Z p u ∧ gradient Z p u = r := by
  obtain ⟨w,hw,hd,hk,hp⟩ := ordered_path ht hz ha h
  refine ⟨(w.i,w.j,w.k),(candidate_iff hd hk).mpr ?_,?_,hp⟩
  · rw [hp]
    exact hw.ei
  · unfold test
    rw [show gradient Z (w.i,w.j,w.k) u = r from hp]
    exact ⟨h.1,small_obstruction ht.le hz hw⟩

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.strict_clear
#print axioms Kasumi.Impact.Envelope.Quadratic.boundary_fails
#print axioms Kasumi.Impact.Envelope.Quadratic.test_correct
#print axioms Kasumi.Impact.Envelope.Quadratic.small_obstruction
#print axioms Kasumi.Impact.Envelope.Quadratic.test_complete
