import SimplexDerivative

/-! The no-through-flow correction is H applied to a potential gradient,
where H = diag(x) - x xᵀ. No division by coordinates is needed. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def H (x z : Pt I) (i : I) := x i * (z i - ∑ j, x j * z j)
def euler (p : Scalar I) (x : Pt I) := ∑ j, x j * D j p x
def bubble (p : Scalar I) (i : I) (x : Pt I) := H x (fun j => D j p x) i
def divergence (v : Field I) (x : Pt I) := ∑ i, D i (v i) x
def op (p : Scalar I) (x : Pt I) := -divergence (bubble p) x
def diagonal (d m : ℕ) : ℝ := m * ((m : ℝ) + d)

variable {n m : ℕ} {p q : Scalar I} {x : Pt I} {i : I}

omit [DecidableEq I] in
theorem H_side (z : Pt I) (h : x i = 0) : H x z i = 0 := by simp [H,h]

omit [DecidableEq I] in
theorem H_cap (z : Pt I) (h : slack x = 0) : ∑ i, H x z i = 0 := by
  have hs : (∑ i, x i) = 1 := (sub_eq_zero.mp h).symm
  simp only [H,mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul,sub_self]

theorem bubble_side (p : Scalar I) (h : x i = 0) : bubble p i x = 0 :=
  H_side _ h

theorem bubble_cap (p : Scalar I) (h : slack x = 0) : ∑ i, bubble p i x = 0 :=
  H_cap (fun j => D j p x) h

theorem divergence_add {u v : Field I} (hu : ∀ i, Poly n (u i)) (hv : ∀ i, Poly m (v i)) :
    divergence (fun i y => u i y + v i y) = fun x => divergence u x + divergence v x := by
  funext x
  simp only [divergence, D_add (hu _) (hv _), sum_add_distrib]

theorem divergence_scale {v : Field I} (hv : ∀ i, Poly n (v i)) (c : ℝ) :
    divergence (fun i y => c * v i y) = fun x => c * divergence v x := by
  funext x
  simp only [divergence,D_scale (hv _), mul_sum]

theorem poly_divergence {v : Field I} (hv : ∀ i, Poly n (v i)) :
    Poly (n-1) (divergence v) :=
  poly_sum _ (p := fun i => D i (v i)) (fun i _ => poly_D (hv i) i)

theorem euler_term (a : Power I) (i : I) (x : Pt I) :
    x i * D i (mon a) x = (a i : ℝ) * mon a x := by
  simp only [D_mon]
  by_cases hi : a i = 0
  · simp [hi]
  rw [mon_axis a i, mon_lower]
  have he : x i ^ a i = x i ^ (a i-1) * x i := by
    rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
  rw [he]
  ring

theorem euler_mon (a : Power I) :
    euler (mon a) = fun x => (total a : ℝ) * mon a x := by
  funext x
  simp only [euler,euler_term,total,Nat.cast_sum,sum_mul]

theorem bubble_add (hp : Poly n p) (hq : Poly m q) :
    bubble (fun x => p x + q x) = fun i x => bubble p i x + bubble q i x := by
  funext i x
  simp only [bubble,H,D_add hp hq,mul_add,sum_add_distrib]
  ring

theorem bubble_scale (hp : Poly n p) (c : ℝ) :
    bubble (fun x => c * p x) = fun i x => c * bubble p i x := by
  funext i x
  simp only [bubble,H,D_scale hp,mul_left_comm (x _) c,← mul_sum]
  ring

theorem bubble_mon (a : Power I) :
    bubble (mon a) = fun i x =>
      (a i : ℝ)*mon a x - (total a : ℝ)*(x i*mon a x) := by
  funext i x
  change x i * (D i (mon a) x - euler (mon a) x) = _
  rw [mul_sub,euler_term,euler_mon]
  ring

theorem poly_bubble (hp : Poly n p) (i : I) : Poly (n+1) (bubble p i) := by
  induction hp with
  | term a ha =>
    rw [bubble_mon]
    have h := Poly.term a ha
    have hc : Poly (n+1) (fun x => x i * mon a x) := by
      rw [Nat.add_comm]
      exact poly_mul (poly_coord i) h
    exact poly_sub ((poly_mono h (Nat.le_succ _)).scale _) (hc.scale _)
  | add h₁ h₂ h₃ h₄ => rw [bubble_add h₁ h₂]; exact h₃.add h₄
  | scale c h ih => rw [bubble_scale h c]; exact ih.scale _

theorem op_add (hp : Poly n p) (hq : Poly m q) :
    op (fun x => p x + q x) = fun x => op p x + op q x := by
  funext x
  unfold op
  rw [bubble_add hp hq, divergence_add (poly_bubble hp) (poly_bubble hq)]
  ring

theorem op_scale (hp : Poly n p) (c : ℝ) :
    op (fun x => c * p x) = fun x => c * op p x := by
  funext x
  unfold op
  rw [bubble_scale hp c,divergence_scale (poly_bubble hp)]
  ring

theorem op_sub (hp : Poly n p) (hq : Poly m q) :
    op (fun x => p x - q x) = fun x => op p x - op q x := by
  have he := op_add hp (hq.scale (-1))
  rw [op_scale hq] at he
  simpa only [neg_one_mul,sub_eq_add_neg] using he

theorem op_const (c : ℝ) : op (fun _ : Pt I => c) = fun _ => 0 := by
  have hd (i : I) : D i (fun _ => c) = fun _ => 0 := funext fun x => (hasD_const i c x).der
  have hb : bubble (fun _ : Pt I => c) = fun _ _ => 0 := by
    funext i x
    simp [bubble,H,hd]
  funext x
  simp only [op,hb,divergence,(hasD_const _ 0 _).der,sum_const_zero,neg_zero]

theorem poly_op (hp : Poly n p) : Poly n (op p) :=
  poly_neg (poly_divergence (poly_bubble hp))

theorem bubble_term_derivative (a : Power I) (i : I) (x : Pt I) :
    D i (bubble (mon a) i) x =
      (a i : ℝ)^2 * mon (lower a i) x -
      (total a : ℝ)*(mon a x + (a i : ℝ)*mon a x) := by
  rw [bubble_mon]
  have hm := Poly.term a le_rfl
  have hd := (regular hm i x).smul (a i : ℝ)
  have hj := ((hasD_coord i i x).times (regular hm i x)).smul (total a : ℝ)
  erw [(hd.minus hj).der]
  simp only [if_true,coord,one_mul,euler_term]
  rw [D_mon]
  ring

theorem op_mon (a : Power I) :
    op (mon a) = fun x => diagonal (Fintype.card I) (total a) * mon a x -
      ∑ i, (a i : ℝ)^2 * mon (lower a i) x := by
  funext x
  simp only [op,divergence,bubble_term_derivative,sum_sub_distrib,← mul_sum,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,← sum_mul,diagonal,total,Nat.cast_sum]
  ring

end Kasumi.Simplex

#print axioms Kasumi.Simplex.H_side
#print axioms Kasumi.Simplex.H_cap
#print axioms Kasumi.Simplex.bubble_side
#print axioms Kasumi.Simplex.bubble_cap
#print axioms Kasumi.Simplex.divergence_add
#print axioms Kasumi.Simplex.divergence_scale
#print axioms Kasumi.Simplex.poly_divergence
#print axioms Kasumi.Simplex.euler_term
#print axioms Kasumi.Simplex.euler_mon
#print axioms Kasumi.Simplex.bubble_add
#print axioms Kasumi.Simplex.bubble_scale
#print axioms Kasumi.Simplex.bubble_mon
#print axioms Kasumi.Simplex.poly_bubble
#print axioms Kasumi.Simplex.op_add
#print axioms Kasumi.Simplex.op_scale
#print axioms Kasumi.Simplex.op_sub
#print axioms Kasumi.Simplex.op_const
#print axioms Kasumi.Simplex.poly_op
#print axioms Kasumi.Simplex.bubble_term_derivative
#print axioms Kasumi.Simplex.op_mon
