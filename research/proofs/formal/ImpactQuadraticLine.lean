import ImpactQuadraticDual

/-! Cancel the common quadratic term. The other active constraints become lines. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}


structure Line where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def cut (z y : Row) : Line :=
  ⟨z.k*y.a-y.k*z.a, z.k*y.b-y.k*z.b, z.k*y.e-y.k*z.e, z.k*y.d-y.k*z.d⟩

def onLine (l : Line) (v : ℝ) (r : Quote) := l.a*r.1+l.b*r.2+l.c+l.d*v=0

def det (l m : Line) := l.a*m.b-l.b*m.a

def coefs (l : Line) := l.a^2+l.b^2

def center (z : Row) : Quote := (z.a/z.k,z.b/z.k)

def offset (l : Line) (v : ℝ) := -(l.c + l.d*v)

def project (l : Line) (x : Quote) (v : ℝ) : Quote :=
  let f := (offset l v-l.a*x.1-l.b*x.2)/coefs l
  (x.1+f*l.a,x.2+f*l.b)

def intersect (l m : Line) (v : ℝ) : Quote :=
  ((offset l v*m.b - l.b*offset m v)/det l m,(l.a*offset m v-offset l v*m.a)/det l m)

def solve (l m : Line) (x : Quote) (v : ℝ) :=
  if det l m ≠ 0 then intersect l m v
  else if coefs l ≠ 0 then project l x v
  else if coefs m ≠ 0 then project m x v
  else x

theorem on_cut {z y : Row} (hz : eval z u r = 0) (hy : eval y u r = 0) :
    onLine (cut z y) u r := by
  unfold onLine cut
  dsimp
  unfold eval at hz hy
  linear_combination z.k*hy - y.k*hz

theorem coefs_eq {l : Line} (h : coefs l = 0) : l.a = 0 ∧ l.b = 0 := by
  unfold coefs at h
  constructor <;> nlinarith [sq_nonneg l.a,sq_nonneg l.b]

theorem intersect_eq {l m : Line} (hd : det l m ≠ 0)
    (hl : onLine l v r) (hm : onLine m v r) : intersect l m v = r := by
  unfold onLine at hl hm
  ext
  · apply (div_eq_iff hd).mpr
    unfold offset det
    linear_combination -m.b*hl + l.b*hm
  · apply (div_eq_iff hd).mpr
    unfold offset det
    linear_combination m.a*hl - l.a*hm

theorem project_eq {l : Line} {x : Quote} (h : coefs l ≠ 0) (hl : onLine l v r)
    (hp : (r.1-x.1)*l.b-(r.2-x.2)*l.a=0) : project l x v = r := by
  unfold onLine at hl
  ext <;> simp only [project,offset] <;> field_simp <;> unfold coefs
  · linear_combination -l.a*hl - l.b*hp
  · linear_combination -l.b*hl + l.a*hp

theorem solve_eq {l m : Line} {x : Quote} {W B C : ℝ} (hw : W ≠ 0)
    (hl : onLine l v r) (hm : onLine m v r)
    (hx : W*(r.1-x.1)=B*l.a+C*m.a) (hy : W*(r.2-x.2)=B*l.b+C*m.b) :
    solve l m x v = r := by
  unfold solve
  split
  · exact intersect_eq (by assumption) hl hm
  rename_i hd
  replace hd := not_not.mp hd
  unfold det at hd
  split
  · apply project_eq (by assumption) hl
    apply (mul_right_injective₀ hw)
    linear_combination l.b*hx - l.a*hy - C*hd
  rename_i hn
  split
  · apply project_eq (by assumption) hm
    apply (mul_right_injective₀ hw)
    linear_combination m.b*hx - m.a*hy + B*hd
  rename_i hp
  obtain ⟨ha,hb⟩ := coefs_eq (not_not.mp hn)
  obtain ⟨hc,hd'⟩ := coefs_eq (not_not.mp hp)
  simp only [ha,hb,hc,hd',mul_zero,add_zero,mul_eq_zero,hw,false_or,sub_eq_zero] at hx hy
  exact Prod.ext hx.symm hy.symm

def path (z y g : Row) (v : ℝ) := solve (cut z y) (cut z g) (center z) v

theorem path_at (h : Stationary Z u r w) (hm : total Z w ≠ 0)
    (hi : (Z w.i).k ≠ 0) : path (Z w.i) (Z w.j) (Z w.k) u = r := by
  refine solve_eq (B := w.b) (C := w.c) (mul_ne_zero hi hm)
    (on_cut h.ei h.ej) (on_cut h.ei h.ek) ?_ ?_
  · have hx := h.hx
    unfold gx at hx
    simp only [total,center,cut]
    field_simp
    linear_combination -((Z w.i).k^2)*hx
  · have hy := h.hy
    unfold gy at hy
    simp only [total,center,cut]
    field_simp
    linear_combination -((Z w.i).k^2)*hy

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.on_cut
#print axioms Kasumi.Impact.Envelope.Quadratic.coefs_eq
#print axioms Kasumi.Impact.Envelope.Quadratic.intersect_eq
#print axioms Kasumi.Impact.Envelope.Quadratic.project_eq
#print axioms Kasumi.Impact.Envelope.Quadratic.solve_eq
#print axioms Kasumi.Impact.Envelope.Quadratic.path_at
