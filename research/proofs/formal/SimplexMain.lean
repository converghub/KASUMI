import SimplexIdentity
import SimplexTolerance
import SimplexForceEstimate
import SimplexConservative
import SimplexMismatch
import SimplexDischarge

/-! Curved P2 triangles and tetrahedra. From checked integer geometry,
matching face data and a grounded pressure graph, obtain a unique
pressure and lifting potential, with physical divergence zero on every
cell. Finite checks give bounds for the assembled advection error and
for outlet backflow at the exact solution. A two-sided estimate is
available for frozen convective forces. All statements concern real
arithmetic at fixed data. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

def planeRule5 := edgeRule uniform5

theorem certified2 {Q : Samples C 2} (hq : Checked Q mixed2) :
    ∃! s, Solved (makeGrid Q adj2 det2) planeVolume4 planeRule4 s :=
  solution (valid_triangle hq) _ _ planeRule5 (by decide) (by decide) (by decide)

theorem certified3 {Q : Samples C 3} (hq : Checked Q mixed3) :
    ∃! s, Solved (makeGrid Q adj3 det3) spaceVolume4 spaceRule5 s :=
  solution (valid_tetrahedron hq) _ _ spaceRule5 (by decide) (by decide) (by decide)

def floorDet (Q : Samples C d) (i : C) :=
  (Q.lowerBound i : ℝ) / decScale (2^Q.exponent i) d

omit [Fintype C] [DecidableEq C] in
theorem floor_positive {Q : Samples C d} {M} (hq : Checked Q M) (i : C) :
    0 < floorDet Q i :=
  div_pos (by exact_mod_cast (hq.orientation i).positive) (decScale_pos (by positivity) _)

omit [Fintype C] [DecidableEq C] in
theorem certified_floor2 {Q : Samples C 2} (hq : Checked Q mixed2) (i : C) (x : Pt Plane)
    (hx : Inside x) : floorDet Q i ≤ (makeGrid Q adj2 det2).volume i x := by
  obtain ⟨_,he,h,_⟩ := orientation2 (domain_quadratic Q i) (by positivity)
    (exact_corners hq i) (hq.orientation i) hx
  exact h.trans_eq he.symm

omit [Fintype C] [DecidableEq C] in
theorem certified_floor3 {Q : Samples C 3} (hq : Checked Q mixed3) (i : C) (x : Pt Space)
    (hx : Inside x) : floorDet Q i ≤ (makeGrid Q adj3 det3).volume i x := by
  obtain ⟨_,he,h,_⟩ := orientation3 (domain_quadratic Q i) (by positivity)
    (exact_corners hq i) (hq.orientation i) hx
  exact h.trans_eq he.symm

omit [Fintype C] [DecidableEq C] in
theorem strictly_conservative :
    Set.InjOn (point regularBend) (simplexSet Plane) ∧
    (∀ x, Inside x → 1/64 ≤ det2 regularBend x) ∧
    ∃ J, Scaled regularBend J 8 ∧ ∀ σ l r, ¬Oriented (mixed2 J) σ l r := by
  obtain ⟨J,hJ⟩ := scaled_regular_bend
  refine ⟨?_,regular_bend_positive,J,hJ,regular_bend_rejected (by norm_num) hJ⟩
  exact injective_convex (geometry2 (bend_degree (1/2) (1/8) (1/8))) (simplex_convex _)
    (fun x hx => (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/64)
      (regular_bend_positive x hx)).ne')

theorem tolerance2 {Q : Samples C 2} (hq : Checked Q mixed2)
    {t : Occurrence C Plane → ℝ} {c : C → Coeff Plane} (hs : Signed Q.mate t)
    {A : C → Word Plane → ℝ} {T : ℝ}
    (ht : TableTest (makeGrid Q adj2 det2) planeRule4 (by decide) t c A (detTable Q mixed2) T) :
    MassTolerance (makeGrid Q adj2 det2) planeVolume4 planeRule4 t c T :=
  tested_tolerance (valid_triangle hq) area_positive planeRule5 (by decide) (by decide)
    (by decide) hs ht (detTable2 hq)

theorem tolerance3 {Q : Samples C 3} (hq : Checked Q mixed3)
    {t : Occurrence C Space → ℝ} {c : C → Coeff Space} (hs : Signed Q.mate t)
    {A : C → Word Space → ℝ} {T : ℝ}
    (ht : TableTest (makeGrid Q adj3 det3) spaceRule5 (by decide) t c A (detTable Q mixed3) T) :
    MassTolerance (makeGrid Q adj3 det3) spaceVolume4 spaceRule5 t c T :=
  tested_tolerance (valid_tetrahedron hq) solid_positive spaceRule5 (by decide) (by decide)
    (by decide) hs ht (detTable3 hq)

theorem certified_backflow2 {Q : Samples C 2} (hq : Checked Q mixed2)
    {e : Occurrence C Plane → Labels Plane} {w t : Occurrence C Plane → ℝ}
    {q : C → ℝ} {r : ℝ} {a b D : ℤ}
    (he : ∀ z ∈ outlets Q.mate Q.mobility, e z (some 1) = z.2)
    (ht : Feasible Q.mate Q.mobility (rawRates (makeGrid Q adj2 det2) planeRule4) t)
    (hr : OutletCertificate (makeGrid Q adj2 det2) planeRule4 t q r)
    (h : Partitions (outlets Q.mate Q.mobility) (Evidence2 Q e w D) a b) :
    ∃! s, Solved (makeGrid Q adj2 det2) planeVolume4 planeRule4 s ∧
      ∀ c, Guarantee (makeGrid Q adj2 det2) planeRule4 (some 1) edgeIntegral
        e w c s t q r a b D := by
  obtain ⟨s,hs,hu⟩ := certified2 hq
  refine ⟨s,⟨hs,?_⟩,fun y hy => hu y hy.1⟩
  intro c
  exact discharge (valid_triangle hq) hs measure2 shift_edge he ht hr
    (fun hh => evidence2 hq c hh) h

theorem certified_backflow3 {Q : Samples C 3} (hq : Checked Q mixed3)
    {e : Occurrence C Space → Labels Space} {w t : Occurrence C Space → ℝ}
    {q : C → ℝ} {r : ℝ} {a b D : ℤ}
    (he : ∀ z ∈ outlets Q.mate Q.mobility, e z (some 2) = z.2)
    (ht : Feasible Q.mate Q.mobility (rawRates (makeGrid Q adj3 det3) spaceRule5) t)
    (hr : OutletCertificate (makeGrid Q adj3 det3) spaceRule5 t q r)
    (h : Partitions (outlets Q.mate Q.mobility) (Evidence3 Q e w D) a b) :
    ∃! s, Solved (makeGrid Q adj3 det3) spaceVolume4 spaceRule5 s ∧
      ∀ c, Guarantee (makeGrid Q adj3 det3) spaceRule5 (some 2) triangleIntegral
        e w c s t q r a b D := by
  obtain ⟨s,hs,hu⟩ := certified3 hq
  refine ⟨s,⟨hs,?_⟩,fun y hy => hu y hy.1⟩
  intro c
  exact discharge (valid_tetrahedron hq) hs measure3 shift_triangle he ht hr
    (fun hh => evidence3 hq c hh) h

end Kasumi.Simplex

#print axioms Kasumi.Simplex.certified2
#print axioms Kasumi.Simplex.certified3
#print axioms Kasumi.Simplex.floor_positive
#print axioms Kasumi.Simplex.certified_floor2
#print axioms Kasumi.Simplex.certified_floor3
#print axioms Kasumi.Simplex.strictly_conservative
#print axioms Kasumi.Simplex.tolerance2
#print axioms Kasumi.Simplex.tolerance3
#print axioms Kasumi.Simplex.certified_backflow2
#print axioms Kasumi.Simplex.certified_backflow3
