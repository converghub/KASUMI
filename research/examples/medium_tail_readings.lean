import medium_tail_shear

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open Global
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Compare a coarse computation with an enclosure for the same exact motion.
The first omitted velocity coordinate costs one state radius and a pointwise
reference gradient costs three. The trial energy test is independent of both. -/
theorem coarse_floor {S : System H} {x y z : State H} {q v u : H} {p : Vec}
    (hp : p ∈ S.b.region) (he : Enclosed S x y 3 (89 / 10^12))
    (hu : ‖u‖ = 1) (hy : ⟪u,y.2.1⟫ = 244726385 / 281474976710656)
    (hz : ⟪u,z.2.1⟫ = 0)
    (hgf : grad S.L y.2.1 p 1 0 = 98479016260014438301 / 122569967458515419136)
    (hgc : grad S.L z.2.1 p 1 0 = 9046058946631281 / 11258999068426240)
    (hbal : |discrepancy S q v z| ≤ 1 / 10^12) :
    869 / 10^9 < dist x z ∧
    903 / 10^12 < |grad S.L x.2.1 p 1 0 - grad S.L z.2.1 p 1 0| ∧
    903 * |discrepancy S q v z| < ‖grad S.L x.2.1 p - grad S.L z.2.1 p‖ := by
  have coord (s r : State H) : |⟪u,s.2.1⟫ - ⟪u,r.2.1⟫| ≤ dist s r := by
    rw [← inner_sub_right,Prod.dist_eq,Prod.dist_eq]
    apply (abs_real_inner_le_norm ..).trans
    rw [hu,one_mul,← dist_eq_norm]
    exact (le_max_left ..).trans (le_max_right ..)
  have hg (a b : H) : |grad S.L a p 1 0 - grad S.L b p 1 0| ≤
      ‖grad S.L a p - grad S.L b p‖ := by
    let F := grad S.L a p - grad S.L b p
    exact (norm_le_pi_norm (F 1) 0).trans (norm_le_pi_norm F 1)
  have hv := (abs_le.mp ((coord x y).trans he.1)).1
  have hw := (abs_le.mp ((hg _ _).trans (he.2.2 p hp).2.2.2)).1
  have hl : 903 / (10:ℝ)^12 < |grad S.L x.2.1 p 1 0 - grad S.L z.2.1 p 1 0| := by
    apply lt_of_lt_of_le _ (le_abs_self _)
    linarith only [hw,hgf,hgc]
  refine ⟨?_,hl,?_⟩
  · apply lt_of_lt_of_le _ ((le_abs_self _).trans (coord x z))
    linarith only [hv,hy,hz]
  · apply lt_of_le_of_lt _ (hl.trans_le (hg _ _))
    linarith only [hbal]

/-- Linear interpolation through the two outside points misses the centre.
A common bound for all three points suffices. -/
theorem bent_interface {S : System H} {x y : State H} {a b c : Vec}
    (ha : a ∈ S.b.region) (hb : b ∈ S.b.region) (hc : c ∈ S.b.region)
    (he : Enclosed S x y 3 (89 / 10^12))
    (h : place S.L y.1 a 1 + place S.L y.1 c 1 - 2 * place S.L y.1 b 1 =
      -2025543564634726272910887 / 465436440551632232261877760) :
    place S.L x.1 a 1 + place S.L x.1 c 1 - 2 * place S.L x.1 b 1 < -43519 / 10^7 := by
  have atPoint (p : Vec) (hp : p ∈ S.b.region) :
      |place S.L x.1 p 1 - place S.L y.1 p 1| ≤ 3 * (89/10^12) :=
    (norm_le_pi_norm (place S.L x.1 p - place S.L y.1 p) 1).trans (he.2.2 p hp).1
  linarith only [h,(abs_le.mp (atPoint a ha)).2,(abs_le.mp (atPoint c hc)).2,
    (abs_le.mp (atPoint b hb)).1]

theorem five_readings {S : System H} {x y : State H}
    (he : Enclosed S x y 3 (89 / 10^12))
    (h0 : y.2.2.1 0 = 2243197369108 / 281474976710656)
    (h1 : y.2.2.1 1 = 2190846812413 / 281474976710656)
    (h2 : y.2.2.1 2 = 540270987467 / 281474976710656)
    (h3 : y.2.2.1 3 = 134877886641 / 281474976710656)
    (hs : y.2.2.2.1 = 4331847271257 / 281474976710656) :
    0 < x.2.2.1 3 ∧ x.2.2.1 3 < x.2.2.1 2 ∧ x.2.2.1 2 < x.2.2.1 1 ∧
    x.2.2.1 1 < x.2.2.1 0 ∧ x.2.2.1 0 < x.2.2.2.1 := by
  have hz := he.2.1
  rw [Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff] at hz
  have hh := hz.1
  rw [dist_eq_norm] at hh
  have h (i : Fin 4) := abs_le.mp (show |x.2.2.1 i - y.2.2.1 i| ≤ 89/10^12 from
    (norm_le_pi_norm (x.2.2.1-y.2.2.1) i).trans hh)
  have hk := hz.2.1
  rw [Real.dist_eq] at hk
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h3,(h 3).1]
  · linarith only [h2,h3,(h 3).2,(h 2).1]
  · linarith only [h1,h2,(h 2).2,(h 1).1]
  · linarith only [h0,h1,(h 1).2,(h 0).1]
  · linarith only [hs,h0,(h 0).2,(abs_le.mp hk).1]

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.coarse_floor
#print axioms Kasumi.FreeBoundary.Medium.Tail.bent_interface
#print axioms Kasumi.FreeBoundary.Medium.Tail.five_readings
