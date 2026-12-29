import ImpactQuadraticSupport

/-! Exact weighted gap identity, including a quantitative bound on pressure and temperature. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}


def mass (Z : ι → Row) (w : Weights ι) :=
  w.a * (Z w.i).d + w.b * (Z w.j).d + w.c * (Z w.k).d
def total (Z : ι → Row) (w : Weights ι) :=
  w.a * (Z w.i).k + w.b * (Z w.j).k + w.c * (Z w.k).k

def Curvature (t : ℝ) (Z : ι → Row) := ∀ i, t * |(Z i).d| ≤ (Z i).k

theorem aggregate (h : Stationary Z u r w) (v : ℝ) (s : Quote) :
    w.a*eval (Z w.i) v s + w.b*eval (Z w.j) v s + w.c*eval (Z w.k) v s =
      mass Z w * (v-u) - total Z w/2 * normSq (s-r) := by
  rw [expansion (Z w.i) u v r,expansion (Z w.j) u v r,expansion (Z w.k) u v r,h.ei,h.ej,h.ek]
  unfold mass total
  linear_combination (s.1-r.1)*h.hx + (s.2-r.2)*h.hy

theorem mass_bound (ht : 0 ≤ t) (hz : Curvature t Z) (h : Stationary Z u r w) :
    t*|mass Z w| ≤ total Z w := by
  have h1 := mul_le_mul_of_nonneg_left
    (abs_add (w.a*(Z w.i).d+w.b*(Z w.j).d) (w.c*(Z w.k).d)) ht
  have h2 := mul_le_mul_of_nonneg_left (abs_add (w.a*(Z w.i).d) (w.b*(Z w.j).d)) ht
  rw [abs_mul w.c,abs_of_pos h.hc] at h1
  rw [abs_mul w.a,abs_mul w.b,abs_of_pos h.ha,abs_of_pos h.hb] at h2
  unfold mass total
  have ha := h.ha
  have hb := h.hb
  have hc := h.hc
  linear_combination h1 + h2 + w.a*(hz w.i) + w.b*(hz w.j) + w.c*(hz w.k)

theorem direction (ht : 0 ≤ t) (hz : Curvature t Z) (h : Stationary Z u r w)
    (hev : Strict Z v) : 0 < mass Z w * (v-u) := by
  obtain ⟨s,hs⟩ := hev
  have hp := add_pos (add_pos (mul_pos h.ha (hs w.i)) (mul_pos h.hb (hs w.j)))
    (mul_pos h.hc (hs w.k))
  rw [aggregate h] at hp
  have hk := (mul_nonneg ht (abs_nonneg _)).trans (mass_bound ht hz h)
  have hn : 0 ≤ normSq (s-r) := by unfold normSq; positivity
  exact lt_of_le_of_lt (by positivity) (sub_pos.mp hp)

theorem gap (h : Stationary Z u r w) (hs : Feasible Z v s) :
    total Z w/2 * normSq (s-r) ≤ mass Z w * (v-u) := by
  rw [← sub_nonneg,← aggregate h]
  exact add_nonneg (add_nonneg (mul_nonneg h.ha.le (hs w.i)) (mul_nonneg h.hb.le (hs w.j)))
    (mul_nonneg h.hc.le (hs w.k))

theorem norm_nonneg (q : Quote) : 0 ≤ normSq q := by unfold normSq; positivity

theorem pinning (ht : 0 ≤ t) (hz : Curvature t Z) (h : Stationary Z u r w)
    (hm : mass Z w ≠ 0) (hs : Feasible Z v s) :
    t/2 * normSq (s-r) ≤ |v-u| := by
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hm)
  calc
    _ = t*|mass Z w|/2 * normSq (s-r) := by ring
    _ ≤ total Z w/2 * normSq (s-r) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mass_bound ht hz h)
        (by norm_num)) (norm_nonneg _)
    _ ≤ mass Z w * (v-u) := gap h hs
    _ ≤ |mass Z w| * |v-u| := by rw [←abs_mul]; exact le_abs_self _

theorem same_quote (ht : 0 < t) (hz : Curvature t Z) (h : Stationary Z u r w)
    (hm : mass Z w ≠ 0) (hs : Feasible Z u s) : s = r := by
  have hp := pinning ht.le hz h hm hs
  rw [sub_self,abs_zero] at hp
  have H := nonpos_of_mul_nonpos_right hp (by positivity)
  rw [normSq,Prod.fst_sub,Prod.snd_sub] at H
  ext
  · nlinarith [sq_nonneg (s.2-r.2)]
  · nlinarith [sq_nonneg (s.1-r.1)]

theorem exact_test [Finite ι] (ht : 0 ≤ t) (hz : Curvature t Z) :
    Boundary Z u r ↔ ∃ w, Stationary Z u r w := by
  refine ⟨extract,?_⟩
  rintro ⟨w,h⟩
  refine ⟨h.feasible,fun hs => ?_⟩
  simpa using direction ht hz h hs

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.aggregate
#print axioms Kasumi.Impact.Envelope.Quadratic.mass_bound
#print axioms Kasumi.Impact.Envelope.Quadratic.direction
#print axioms Kasumi.Impact.Envelope.Quadratic.gap
#print axioms Kasumi.Impact.Envelope.Quadratic.norm_nonneg
#print axioms Kasumi.Impact.Envelope.Quadratic.pinning
#print axioms Kasumi.Impact.Envelope.Quadratic.same_quote
#print axioms Kasumi.Impact.Envelope.Quadratic.exact_test
