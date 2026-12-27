import SimplexAssembly

/-! The sampled algebraic error enters as a *centered* interpolation
error. The pointwise box bound is attained, separately at every point,
by some coefficient vector. No statistical independence is assumed. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n : ℕ} {p : Scalar I}

def centered (a : Index I n) (x : Pt I) := lagrange a x - avg (lagrange a)
def response (r : Index I n → ℝ) (x : Pt I) := ∑ a, r a * centered a x
def radius (ε : Index I n → ℝ) (x : Pt I) := ∑ a, ε a * |centered a x|

def sampleError (p : Scalar I) (c : Index I n → ℝ) (a : Index I n) :=
  p (node a) - assembled c a

def localDiv (p : Scalar I) (c : Index I n → ℝ) (x : Pt I) :=
  p x + divergence (bubble (expansion c)) x

theorem avg_interp (f : Index I n → ℝ) : avg (interp f) = ∑ a, f a * avg (lagrange a) := by
  unfold interp
  rw [avg_sum univ (p := fun a x => f a * lagrange a x)
    (fun a _ => (poly_lagrange a).scale _)]
  exact sum_congr rfl (fun a _ => avg_scale (poly_lagrange a) (f a))

theorem centered_interp (f : Index I n → ℝ) (x : Pt I) :
    response f x = interp f x - avg (interp f) := by
  rw [avg_interp,interp,response,← sum_sub_distrib]
  exact sum_congr rfl fun a _ => mul_sub _ _ _

theorem centered_reproduces (hn : n ≠ 0) (hp : Poly n p) (x : Pt I) :
    response (fun a : Index I n => p (node a)) x = p x - avg p := by
  rw [centered_interp,reconstruct hn hp]

theorem local_div_exact (hn : n ≠ 0) (hp : Poly n p) (c : Index I n → ℝ) (x : Pt I) :
    localDiv p c x = avg p + response (sampleError p c) x := by
  have h := poly_sub hp (poly_tri (poly_expansion c))
  have hh := centered_reproduces hn h x
  rw [avg_sub hp (poly_tri (poly_expansion c)),avg_tri (poly_expansion c)] at hh
  unfold sampleError localDiv
  rw [assembled_eq]
  unfold rows
  rw [hh,tri,op]
  ring

theorem response_bound {r ε : Index I n → ℝ} (hr : ∀ a, |r a| ≤ ε a) (x : Pt I) :
    |response r x| ≤ radius ε x := by
  unfold response radius
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hr a) (abs_nonneg _)

theorem local_div_bound (hn : n ≠ 0) (hp : Poly n p) (c : Index I n → ℝ)
    {ε : Index I n → ℝ} (hr : ∀ a, |sampleError p c a| ≤ ε a) (x : Pt I) :
    |localDiv p c x - avg p| ≤ radius ε x := by
  rw [local_div_exact hn hp,add_sub_cancel_left]
  exact response_bound hr x

theorem sample_error_surj (hn : n ≠ 0) (p : Scalar I) (f : Index I n → ℝ) :
    ∃ c, sampleError p c = f := by
  obtain ⟨c,h,_⟩ := assembled_result hn (fun a => p (node a)-f a)
  exact ⟨c,funext fun a => by simp only [sampleError,h,sub_sub_cancel]⟩

theorem local_div_attained (hn : n ≠ 0) (hp : Poly n p)
    {ε : Index I n → ℝ} (he : ∀ a, 0 ≤ ε a) (x : Pt I) {s : ℝ} (hs : |s| = 1) :
    ∃ c : Index I n → ℝ, (∀ a, |sampleError p c a| = ε a) ∧
      localDiv p c x = avg p + s * radius ε x := by
  let f (a : Index I n) := if 0 ≤ centered a x then s * ε a else -(s * ε a)
  obtain ⟨c,h⟩ := sample_error_surj hn p f
  refine ⟨c,?_,?_⟩
  · intro a
    rw [h]
    simp only [f]
    split <;> simp only [abs_neg,abs_mul,hs,abs_of_nonneg (he a),one_mul]
  · rw [local_div_exact hn hp,h,response,radius,mul_sum]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : 0 ≤ centered a x
    · rw [abs_of_nonneg ha,← mul_assoc]
      simp only [f,if_pos ha]
    · rw [abs_of_neg (lt_of_not_ge ha)]
      simp only [f,if_neg ha]
      ring

theorem shifted_attained (hn : n ≠ 0) (hp : Poly n p)
    {ε : Index I n → ℝ} (he : ∀ a, 0 ≤ ε a) (x : Pt I) (b : ℝ) :
    ∃ c : Index I n → ℝ, (∀ a, |sampleError p c a| = ε a) ∧
      |localDiv p c x + b| = |avg p + b| + radius ε x := by
  have hε : 0 ≤ radius ε x :=
    sum_nonneg fun a _ => mul_nonneg (he a) (abs_nonneg _)
  by_cases hz : 0 ≤ avg p + b
  · obtain ⟨c,h,hc⟩ := local_div_attained hn hp he x (s := 1) (by simp)
    refine ⟨c,h,?_⟩
    rw [hc,one_mul,abs_of_nonneg hz,abs_of_nonneg (by linarith)]
    ring
  · obtain ⟨c,h,hc⟩ := local_div_attained hn hp he x (s := -1) (by simp)
    refine ⟨c,h,?_⟩
    rw [hc,neg_one_mul,abs_of_neg (lt_of_not_ge hz),abs_of_neg (by linarith)]
    ring

end Kasumi.Simplex

#print axioms Kasumi.Simplex.avg_interp
#print axioms Kasumi.Simplex.centered_interp
#print axioms Kasumi.Simplex.centered_reproduces
#print axioms Kasumi.Simplex.local_div_exact
#print axioms Kasumi.Simplex.response_bound
#print axioms Kasumi.Simplex.local_div_bound
#print axioms Kasumi.Simplex.sample_error_surj
#print axioms Kasumi.Simplex.local_div_attained
#print axioms Kasumi.Simplex.shifted_attained
