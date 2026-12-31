import ImpactBlockingDual

/-! Circuit weights consist of inner products and determinants of the price gradients.
They can be taken in the same field as those gradients. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {K : Subfield ℝ} {Z : ι → Row} {u : ℝ} {r : Quote}
  {x y z : ι → ℝ} {c : Price.Index ι}

def weightOver (K : Subfield ℝ) (w : Weights ι) :=
  w.a ∈ K ∧ w.b ∈ K ∧ w.c ∈ K

def circuit (x y : ι → ℝ) : Price.Index ι → Weights ι
  | .inl i => ⟨i,i,i,1,1,1⟩
  | .inr (.inl (i,j)) =>
    ⟨i,j,j,-Price.dot x y i j,Price.dot x y i i/2,Price.dot x y i i/2⟩
  | .inr (.inr (i,j,k)) =>
    ⟨i,j,k,Price.det x y j k,Price.det x y k i,Price.det x y i j⟩

theorem circuit_over (hx : ∀ i, x i ∈ K) (hy : ∀ i, y i ∈ K) :
    weightOver K (circuit x y c) := by
  rcases c with i|⟨i,j⟩|⟨i,j,k⟩ <;> simp only [weightOver,circuit,Price.det,Price.dot] <;>
    repeat' first | constructor | apply hx | apply hy | exact K.one_mem | exact two_mem K |
      apply K.neg_mem | apply K.div_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem

theorem circuit_laws (ha : Price.Active x y c) (hb : Price.value x y z c ≤ 0) :
    let w := circuit x y c
    0 < w.a ∧ 0 < w.b ∧ 0 < w.c ∧
    w.a * z w.i + w.b * z w.j + w.c * z w.k ≤ 0 ∧
    w.a * x w.i + w.b * x w.j + w.c * x w.k = 0 ∧
    w.a * y w.i + w.b * y w.j + w.c * y w.k = 0 := by
  rcases c with i|⟨i,j⟩|⟨i,j,k⟩ <;> simp only [circuit,Price.Active,Price.value] at *
  · exact ⟨one_pos,one_pos,one_pos,by linarith,by simp [ha],by simp [ha]⟩
  · have hi := Price.dot_positive (a := x) (b := y) (i := i)
      (fun h => (ne_of_lt ha.2) (by simp [Price.dot,h]))
    refine ⟨neg_pos.mpr ha.2,by positivity,by positivity,by linarith,?_⟩
    have h := ha.1
    unfold Price.dot
    unfold Price.det at h
    constructor
    · linear_combination -(y i)*h
    · linear_combination x i*h
  refine ⟨ha.1,ha.2.1,ha.2.2,hb,?_⟩
  unfold Price.det
  constructor <;> ring

theorem circuit_stationary (hf : Feasible Z u r)
    (ha : Price.Active (fun i => gx (Z i) r) (fun i => gy (Z i) r) c)
    (hb : Price.value (fun i => gx (Z i) r) (fun i => gy (Z i) r)
      (fun i => eval (Z i) u r) c ≤ 0) :
    Stationary Z u r (circuit (fun i => gx (Z i) r) (fun i => gy (Z i) r) c) := by
  let w := circuit (fun i => gx (Z i) r) (fun i => gy (Z i) r) c
  obtain ⟨h1,h2,h3,hs,hx,hy⟩ := circuit_laws ha hb
  have hi := mul_nonneg h1.le (hf w.i)
  have hj := mul_nonneg h2.le (hf w.j)
  have hk := mul_nonneg h3.le (hf w.k)
  dsimp only [w] at hi hj hk
  exact ⟨hf,h1,h2,h3,
    (mul_eq_zero.mp (hi.antisymm (by linarith)).symm).resolve_left h1.ne',
    (mul_eq_zero.mp (hj.antisymm (by linarith)).symm).resolve_left h2.ne',
    (mul_eq_zero.mp (hk.antisymm (by linarith)).symm).resolve_left h3.ne',hx,hy⟩

theorem extract_over [Finite ι] (hz : ∀ i, rowOver K (Z i)) (hr : quoteOver K r)
    (h : Boundary Z u r) : ∃ w, Stationary Z u r w ∧ weightOver K w := by
  letI := Fintype.ofFinite ι
  obtain ⟨c,ha,hb⟩ := Quadratic.blocked h
  refine ⟨_,circuit_stationary h.1 ha hb,circuit_over ?_ ?_⟩
  · intro i
    exact K.sub_mem (hz i).2.2.1 (K.mul_mem (hz i).2.2.2.2 hr.1)
  intro i
  exact K.sub_mem (hz i).2.2.2.1 (K.mul_mem (hz i).2.2.2.2 hr.2)

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.circuit_over
#print axioms Kasumi.Impact.Envelope.Blocking.circuit_laws
#print axioms Kasumi.Impact.Envelope.Blocking.circuit_stationary
#print axioms Kasumi.Impact.Envelope.Blocking.extract_over
