import ImpactQuadraticTangent

/-! A certificate with at most three positive multipliers. Repetitions pad shorter supports. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace


variable {ι : Type*} {Z : ι → Row} {u : ℝ} {r : Quote}
open Price

theorem active_weights (x y z : ι → ℝ) (hs : ∀ i, 0 ≤ z i)
    (p : Index ι) (ha : Active x y p) (hb : value x y z p ≤ 0) :
    ∃ (i j k : ι) (a b c : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧
    z i = 0 ∧ z j = 0 ∧ z k = 0 ∧
    a*x i+b*x j+c*x k=0 ∧ a*y i+b*y j+c*y k=0 := by
  suffices ∃ (i j k : ι) (a b c : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧ a*z i+b*z j+c*z k≤0 ∧
      a*x i+b*x j+c*x k=0 ∧ a*y i+b*y j+c*y k=0 by
    obtain ⟨i,j,k,a,b,c,ha',hb',hc',hz,hx,hy⟩ := this
    have h1 := mul_nonneg ha'.le (hs i)
    have h2 := mul_nonneg hb'.le (hs j)
    have h3 := mul_nonneg hc'.le (hs k)
    exact ⟨i,j,k,a,b,c,ha',hb',hc',
      (mul_eq_zero.mp (h1.antisymm (by linarith)).symm).resolve_left ha'.ne',
      (mul_eq_zero.mp (h2.antisymm (by linarith)).symm).resolve_left hb'.ne',
      (mul_eq_zero.mp (h3.antisymm (by linarith)).symm).resolve_left hc'.ne',hx,hy⟩
  rcases p with i|⟨i,j⟩|⟨i,j,k⟩
  · change x i = 0 ∧ y i = 0 at ha
    change z i ≤ 0 at hb
    exact ⟨i,i,i,1,1,1,one_pos,one_pos,one_pos,by linarith,by simp [ha],by simp [ha]⟩
  · change det x y i j = 0 ∧ dot x y i j < 0 at ha
    have hi := Price.dot_positive (a := x) (b := y) (i := i)
      (fun h => (ne_of_lt ha.2) (by simp [dot,h]))
    change -dot x y i j * z i + dot x y i i * z j ≤ 0 at hb
    refine ⟨i,j,j,-dot x y i j,dot x y i i / 2,dot x y i i / 2,neg_pos.mpr ha.2,
      by positivity,by positivity,by linarith,?_⟩
    obtain ⟨h,_⟩ := ha
    unfold Price.dot
    unfold Price.det at h
    constructor
    · linear_combination -(y i) * h
    · linear_combination x i * h
  · change 0 < det x y j k ∧ 0 < det x y k i ∧ 0 < det x y i j at ha
    refine ⟨i,j,k,det x y j k,det x y k i,det x y i j,ha.1,ha.2.1,ha.2.2,hb,?_⟩
    unfold Price.det
    constructor <;> ring

structure Weights (ι : Type*) where
  i : ι
  j : ι
  k : ι
  a : ℝ
  b : ℝ
  c : ℝ

structure Stationary (Z : ι → Row) (u : ℝ) (r : Quote) (w : Weights ι) : Prop where
  feasible : Feasible Z u r
  ha : 0 < w.a
  hb : 0 < w.b
  hc : 0 < w.c
  ei : eval (Z w.i) u r = 0
  ej : eval (Z w.j) u r = 0
  ek : eval (Z w.k) u r = 0
  hx : w.a * gx (Z w.i) r + w.b * gx (Z w.j) r + w.c * gx (Z w.k) r = 0
  hy : w.a * gy (Z w.i) r + w.b * gy (Z w.j) r + w.c * gy (Z w.k) r = 0

theorem extract [Finite ι] (h : Boundary Z u r) :
    ∃ w, Stationary Z u r w := by
  letI := Fintype.ofFinite ι
  obtain ⟨p,ha,hb⟩ := blocked h
  obtain ⟨i,j,k,a,b,c,a0,b0,c0,hi,hj,hk,hx,hy⟩ := active_weights _ _ _ h.1 p ha hb
  exact ⟨⟨i,j,k,a,b,c⟩,h.1,a0,b0,c0,hi,hj,hk,hx,hy⟩

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.active_weights
#print axioms Kasumi.Impact.Envelope.Quadratic.extract
