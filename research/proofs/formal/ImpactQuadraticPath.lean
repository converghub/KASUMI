import ImpactQuadraticLine

/-! At a boundary point the hidden pressure and temperature lie on a computable affine line. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}


def rotate (w : Weights ι) : Weights ι := ⟨w.j,w.k,w.i,w.b,w.c,w.a⟩

theorem rotated (h : Stationary Z u r w) : Stationary Z u r (rotate w) := by
  refine ⟨h.feasible,h.hb,h.hc,h.ha,h.ej,h.ek,h.ei,?_,?_⟩
  · simp only [rotate]
    linarith only [h.hx]
  · simp only [rotate]
    linarith only [h.hy]

theorem ordered (h : Stationary Z u r w) (hm : mass Z w ≠ 0) :
    ∃ w', Stationary Z u r w' ∧ (Z w'.i).d ≠ 0 := by
  by_cases hi : (Z w.i).d = 0
  · by_cases hj : (Z w.j).d = 0
    · refine ⟨_,rotated (rotated h),fun hk => hm ?_⟩
      change (Z w.k).d = 0 at hk
      simp [mass,hi,hj,hk]
    exact ⟨_,rotated h,hj⟩
  exact ⟨_,h,hi⟩

theorem ordered_path [Finite ι] (ht : 0 < t) (hz : Curvature t Z)
    (ha : Strict Z v) (h : Boundary Z u r) :
    ∃ w, Stationary Z u r w ∧ (Z w.i).d ≠ 0 ∧ 0 < (Z w.i).k ∧
      path (Z w.i) (Z w.j) (Z w.k) u = r := by
  obtain ⟨w,hw⟩ := extract h
  obtain ⟨w',hw',hd⟩ := ordered hw (left_ne_zero_of_mul (direction ht.le hz hw ha).ne')
  have hk := lt_of_lt_of_le (mul_pos ht (abs_pos.mpr hd)) (hz w'.i)
  have hm := left_ne_zero_of_mul (direction ht.le hz hw' ha).ne'
  have hp := lt_of_lt_of_le (mul_pos ht (abs_pos.mpr hm)) (mass_bound ht.le hz hw')
  exact ⟨_,hw',hd,hk,path_at hw' hp.ne' hk.ne'⟩

def affine (r s : Quote) (v : ℝ) : Quote := (r.1 + s.1*v,r.2 + s.2*v)

theorem solve_affine (l m : Line) (x : Quote) (u : ℝ) :
    solve l m x u = affine (solve l m x 0) (solve l m x 1 - solve l m x 0) u := by
  unfold solve
  split_ifs <;> ext <;>
    simp only [affine,Prod.fst_sub,Prod.snd_sub,project,intersect,offset] <;> ring

theorem path_affine (z y g : Row) (u : ℝ) :
    path z y g u = affine (path z y g 0) (path z y g 1 - path z y g 0) u :=
  solve_affine _ _ _ _

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.rotated
#print axioms Kasumi.Impact.Envelope.Quadratic.ordered
#print axioms Kasumi.Impact.Envelope.Quadratic.ordered_path
#print axioms Kasumi.Impact.Envelope.Quadratic.solve_affine
#print axioms Kasumi.Impact.Envelope.Quadratic.path_affine
