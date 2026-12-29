import ImpactQuadraticCross

/-! No lower row can mix with an upper or axis row in a stationary certificate. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {A : ι → Reading} {f : Plane → ℝ} {τ σ L H : ℝ}


theorem isolated (h : Stationary Z u r w)
    (hj : 0 ≤ cross (Z w.i) (Z w.j) r)
    (hk : 0 ≤ cross (Z w.i) (Z w.k) r) :
    gx (Z w.i) r = 0 ∧ gy (Z w.i) r = 0 := by
  have he : w.a * (gx (Z w.i) r ^2 + gy (Z w.i) r ^2) +
      w.b * cross (Z w.i) (Z w.j) r + w.c * cross (Z w.i) (Z w.k) r = 0 := by
    unfold cross
    linear_combination gx (Z w.i) r*h.hx + gy (Z w.i) r*h.hy
  have h0 := mul_nonneg h.hb.le hj
  have h1 := mul_nonneg h.hc.le hk
  have hp : gx (Z w.i) r ^2 + gy (Z w.i) r ^2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith only [h0,h1,he]) h.ha
  constructor <;> nlinarith [sq_nonneg (gx (Z w.i) r),sq_nonneg (gy (Z w.i) r)]

theorem slater {z : Row} (hk : 0 ≤ z.k) (hu : eval z u r = 0) (hv : 0 < eval z v s) :
    0 < z.d*(v-u)+gx z r*(s.1-r.1)+gy z r*(s.2-r.2) := by
  rw [expansion z u v r,hu,zero_add] at hv
  exact (mul_nonneg (div_nonneg hk (by norm_num)) (norm_nonneg _)).trans_lt (sub_pos.mp hv)

theorem no_isolated (ht : 0 < t) (hz : Curvature t Z)
    (h : Stationary Z u r w) (hv : Strict Z v)
    (hj : 0 ≤ cross (Z w.i) (Z w.j) r)
    (hk : 0 ≤ cross (Z w.i) (Z w.k) r)
    (hd : (Z w.i).d * (Z w.j).d ≤ 0)
    (he : (Z w.i).d * (Z w.k).d ≤ 0) : False := by
  have hn (i : ι) := (mul_nonneg ht.le (abs_nonneg _)).trans (hz i)
  obtain ⟨s,hs⟩ := hv
  obtain ⟨hx,hy⟩ := isolated h hj hk
  have hi := slater (hn _) h.ei (hs _)
  rw [hx,hy,zero_mul,zero_mul,add_zero,add_zero] at hi
  have hp := add_pos (mul_pos h.hb (slater (hn _) h.ej (hs _)))
    (mul_pos h.hc (slater (hn _) h.ek (hs _)))
  have h1 := h.hx
  have h2 := h.hy
  rw [hx,mul_zero,zero_add] at h1
  rw [hy,mul_zero,zero_add] at h2
  have h3 : 0 < (w.b*(Z w.j).d+w.c*(Z w.k).d)*(v-u) := by
    linear_combination hp + (s.1-r.1)*h1 + (s.2-r.2)*h2
  have h4 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos h.hb.le hd)
    (mul_nonpos_of_nonneg_of_nonpos h.hc.le he)
  have h5 := mul_nonpos_of_nonpos_of_nonneg h4 (sq_nonneg (v-u))
  have h6 := mul_pos hi h3
  linarith only [h6,h5]

variable {w : Weights (Side ι)}

theorem one_kind (ht : 0 < t) (ha : FitsTable t A)
    (h : Stationary (rows t τ σ A) u r w) (hv : Strict (rows t τ σ A) v) :
    let Z := rows t τ σ A
    (IsLower (Z w.i) ∧ IsLower (Z w.j) ∧ IsLower (Z w.k)) ∨
      (¬ IsLower (Z w.i) ∧ ¬ IsLower (Z w.j) ∧ ¬ IsLower (Z w.k)) := by
  let Z := rows t τ σ A
  have hd (i j) (he : eval (Z i) u r = 0) (hf : eval (Z j) u r = 0)
      (h' : ¬ (IsLower (Z i) ↔ IsLower (Z j))) :
      0 ≤ cross (Z i) (Z j) r ∧ (Z i).d*(Z j).d ≤ 0 := by
    by_cases h1 : IsLower (Z i)
    · have h2 : ¬ IsLower (Z j) := fun a => h' (iff_of_true h1 a)
      exact ⟨cross_nonneg ht ha _ _ h1 h2 he hf,
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1) (not_lt.mp h2)⟩
    have h2 : IsLower (Z j) := Classical.byContradiction fun a => h' (iff_of_false h1 a)
    rw [cross_symm]
    exact ⟨cross_nonneg ht ha _ _ h2 h1 hf he,
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h1) (le_of_lt h2)⟩
  have unique (b : Weights (Side ι)) (hb : Stationary Z u r b) :
      (IsLower (Z b.i) ↔ IsLower (Z b.j)) ∨ (IsLower (Z b.i) ↔ IsLower (Z b.k)) := by
    by_contra hh
    rw [not_or] at hh
    obtain ⟨h1,h2⟩ := hd _ _ hb.ei hb.ej hh.1
    obtain ⟨h3,h4⟩ := hd _ _ hb.ei hb.ek hh.2
    exact no_isolated ht (observations t τ σ A) hb hv h1 h3 h2 h4
  have h1 := unique w h
  have h2 := unique _ (rotated h)
  have h3 := unique _ (rotated (rotated h))
  simp only [rotate] at h2 h3
  change (IsLower (Z w.i) ∧ IsLower (Z w.j) ∧ IsLower (Z w.k)) ∨
    (¬ IsLower (Z w.i) ∧ ¬ IsLower (Z w.j) ∧ ¬ IsLower (Z w.k))
  tauto

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.isolated
#print axioms Kasumi.Impact.Envelope.Quadratic.slater
#print axioms Kasumi.Impact.Envelope.Quadratic.no_isolated
#print axioms Kasumi.Impact.Envelope.Quadratic.one_kind
