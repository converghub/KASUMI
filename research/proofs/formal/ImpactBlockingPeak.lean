import ImpactBlockingProfile

/-! The one-sided program always has a solution. Even a zero or negative peak has
unique optimizing prices. The strict width spectrum is the whole open lower ray. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

def blend (v u x : ℝ) (s r : Quote) : Quote :=
  ((u-x)/(u-v)) • s + ((x-v)/(u-v)) • r

theorem strict_blend {z : Row} {x : ℝ} (hk : 0 ≤ z.k) (hv : v < x) (hu : x < u)
    (h1 : 0 < eval z v s) (h2 : 0 ≤ eval z u r) :
    0 < eval z x (blend v u x s r) := by
  let a := (u-x)/(u-v)
  let b := (x-v)/(u-v)
  have hd := sub_pos.mpr (hv.trans hu)
  have ha : 0 < a := div_pos (sub_pos.mpr hu) hd
  have hb : 0 < b := div_pos (sub_pos.mpr hv) hd
  have hsum : b = 1-a := by unfold a b; field_simp
  have hx : x = a*v+b*u := by unfold a b; field_simp; ring
  have hid : eval z x (blend v u x s r) =
      a*eval z v s+b*eval z u r+z.k/2*a*b*normSq (s-r) := by
    change eval z x (a • s + b • r) = _
    rw [hx,hsum]
    simp only [eval,normSq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [hid]
  have hn := Quadratic.norm_nonneg (s-r)
  positivity

theorem blend_prices {x : ℝ} (ht : 0 < t) (hv : v < x) (hu : x < u)
    (h1 : ∀ i, 0 < eval (width t τ σ p q A i) v s)
    (h2 : Feasible (width t τ σ p q A) u r) :
    ∀ i, 0 < eval (width t τ σ p q A i) x (blend v u x s r) := by
  intro i
  apply strict_blend _ hv hu (h1 i) (h2 i)
  rw [← curvature_eq]
  positivity

variable {w : Weights (Cut ι)}

theorem mass_neg (h : Stationary (width t τ σ p q A) u r w)
    (ht : 0 < t) (hs : Strict (width t τ σ p q A) v) :
    mass (width t τ σ p q A) w < 0 := by
  have hn := left_ne_zero_of_mul (direction (by positivity : 0 ≤ 2*t)
    (curvature t τ σ p q A) h hs).ne'
  have h0 (i : Cut ι) : (width t τ σ p q A i).d ≤ 0 := not_lt.mp (upper_only i)
  exact lt_of_le_of_ne (add_nonpos (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos h.ha.le (h0 w.i))
    (mul_nonpos_of_nonneg_of_nonpos h.hb.le (h0 w.j)))
    (mul_nonpos_of_nonneg_of_nonpos h.hc.le (h0 w.k))) hn

variable [Finite ι] [Nonempty ι]

theorem peak (ht : 0 < t) (τ σ p q : ℝ) (A : ι → Reading) :
    ∃ u r w, Stationary (width t τ σ p q A) u r w := by
  obtain ⟨_,_,hs⟩ := baseline t τ σ p q A
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨u,r,w,h,_⟩ := exists_certificate (by positivity : 0 < 2*t)
    (curvature t τ σ p q A) hs (μ := -1) (i := .inl (i,i))
    (by norm_num [width,pairRow])
  exact ⟨u,r,w,h⟩

theorem drop (ht : 0 < t) (h : Stationary (width t τ σ p q A) u r w)
    (hv : Feasible (width t τ σ p q A) v s) : t*normSq (s-r) ≤ u-v := by
  have hz := curvature t τ σ p q A
  obtain ⟨_,_,hs⟩ := baseline t τ σ p q A
  have hm := mass_neg h ht hs
  have ht' : 0 < 2*t := by positivity
  have hd := sub_nonpos.mp (nonpos_of_mul_nonneg_right (signed_gap ht' hz h hv) hm)
  have hp := pinning ht'.le hz h hm.ne hv
  rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hd),mul_div_cancel_left₀ _ two_ne_zero] at hp

theorem spectrum (ht : 0 < t) (h : Stationary (width t τ σ p q A) u r w) (x : ℝ) :
    Strict (width t τ σ p q A) x ↔ x < u := by
  constructor
  · intro hx
    exact sub_neg.mp (neg_of_mul_pos_right
      (direction (by positivity : 0 ≤ 2*t) (curvature t τ σ p q A) h hx)
      (mass_neg h ht hx).le)
  intro hx
  let z : Quote := (p+1,q+1)
  obtain ⟨i,j,hm⟩ := minima t τ σ A z
  let y := low t τ σ A z i + high t τ σ A z j
  have hl : min y x-1 < x := by linarith [min_le_right y x]
  refine ⟨_,blend_prices ht hl hx ((open_width hm).mpr ⟨?_,?_,?_⟩) h.feasible⟩
  · change p < p + 1; linarith
  · change q < q + 1; linarith
  change min y x-1 < y
  linarith [min_le_left y x]

theorem decision (ht : 0 < t) (h : Stationary (width t τ σ p q A) u r w) :
    (∃ v, Strict (sensor t τ σ p q A) v) ↔ 0 < u := by
  rw [reduce,spectrum ht h]

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.strict_blend
#print axioms Kasumi.Impact.Envelope.Blocking.blend_prices
#print axioms Kasumi.Impact.Envelope.Blocking.mass_neg
#print axioms Kasumi.Impact.Envelope.Blocking.peak
#print axioms Kasumi.Impact.Envelope.Blocking.drop
#print axioms Kasumi.Impact.Envelope.Blocking.spectrum
#print axioms Kasumi.Impact.Envelope.Blocking.decision
