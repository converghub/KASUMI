import SimplexBubble

/-! The constant coefficient is kept as a separate slot. On every
positive degree layer the augmented operator acts by the nonzero scalar
m(m+d), modulo lower degrees. The proof constructs the inverse by descending
these layers and shows that the construction is independent of the degree cap. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def tri (p : Scalar I) (x : Pt I) := p 0 + op p x

variable {n m : ℕ} {p q : Scalar I}

theorem tri_const (c : ℝ) : tri (fun _ : Pt I => c) = fun _ => c := by
  funext x; simp [tri,op_const]

theorem tri_add (hp : Poly n p) (hq : Poly m q) :
    tri (fun x => p x + q x) = fun x => tri p x + tri q x := by
  funext x; rw [tri,op_add hp hq,tri,tri]; ring

theorem tri_sub (hp : Poly n p) (hq : Poly m q) :
    tri (fun x => p x - q x) = fun x => tri p x - tri q x := by
  funext x; rw [tri,op_sub hp hq,tri,tri]; ring

theorem tri_scale (hp : Poly n p) (c : ℝ) :
    tri (fun x => c * p x) = fun x => c * tri p x := by
  funext x; rw [tri,op_scale hp,tri]; ring

theorem poly_tri (hp : Poly n p) : Poly n (tri p) :=
  (poly_const _ (p 0)).add (poly_op hp)

theorem poly_remainder (a : Power I) (ha : total a ≤ n+1) :
    Poly n (fun x => ∑ i, (a i : ℝ)^2 * mon (lower a i) x) := by
  refine poly_sum _ (p := fun i x => (a i : ℝ)^2 * mon (lower a i) x) fun i _ => ?_
  by_cases hi : a i = 0
  · simpa [hi] using poly_const (I := I) n 0
  have := lower_degree a i hi
  exact .scale _ (.term _ (by omega))

theorem tri_layer (hp : Poly (n+1) p) :
    Poly n (fun x => tri p x - diagonal (Fintype.card I) (n+1) * p x) := by
  induction hp with
  | term a ha =>
    rcases Nat.eq_or_lt_of_le ha with he | hl
    · have h := poly_remainder a ha
      have ht (x : Pt I) : tri (mon a) x - diagonal (Fintype.card I) (n+1) * mon a x =
          -(∑ i, (a i : ℝ)^2 * mon (lower a i) x) := by
        rw [tri,op_mon,mon_origin a (by omega),he]
        ring
      simpa only [ht] using (show Poly n (fun x => -(∑ i, (a i : ℝ)^2 * mon (lower a i) x))
        from poly_neg h)
    · have h := Poly.term a (Nat.le_of_lt_succ hl)
      exact poly_sub (poly_tri h) (h.scale _)
  | @add f g h₁ h₂ h₃ h₄ =>
    rw [tri_add h₁ h₂]
    simpa only [mul_add,add_sub_add_comm] using h₃.add h₄
  | @scale c f h ih =>
    rw [tri_scale h]
    simpa only [mul_sub,mul_left_comm (diagonal _ _) c] using ih.scale c

theorem diagonal_ne (d n : ℕ) : diagonal d (n+1) ≠ 0 := by
  unfold diagonal
  positivity

theorem tri_zero (hp : Poly n p) (hz : tri p = fun _ => 0) : p = fun _ => 0 := by
  induction n with
  | zero =>
    have hc := poly_zero_degree hp
    rw [hc,tri_const] at hz
    exact hc.trans hz
  | succ n ih =>
    have hl := (tri_layer hp).scale (-(diagonal (Fintype.card I) (n+1))⁻¹)
    rw [hz] at hl
    apply ih
    convert hl using 1
    funext x
    field_simp [diagonal_ne]

theorem tri_inj (hp : Poly n p) (hq : Poly m q) (he : tri p = tri q) : p = q := by
  have hd := poly_sub (poly_mono hp (le_max_left n m)) (poly_mono hq (le_max_right n m))
  have hz := tri_zero hd (by rw [tri_sub hp hq,he]; simp)
  exact funext fun x => sub_eq_zero.mp (congrFun hz x)

theorem tri_surj (hp : Poly n p) : ∃ q, Poly n q ∧ tri q = p := by
  induction n generalizing p with
  | zero =>
    have hc := poly_zero_degree hp
    exact ⟨p,hp,by rw [hc,tri_const]⟩
  | succ n ih =>
    obtain ⟨q,hq,he⟩ := ih (tri_layer hp)
    let s := diagonal (Fintype.card I) (n+1)
    have hs : s ≠ 0 := diagonal_ne _ _
    have h := poly_sub hp (poly_mono hq (Nat.le_succ n))
    refine ⟨_,h.scale s⁻¹,?_⟩
    rw [tri_scale h,tri_sub hp hq,he]
    funext x
    change s⁻¹ * (tri p x - (tri p x - s * p x)) = _
    field_simp

theorem tri_unique (hp : Poly n p) : ∃! q, Poly n q ∧ tri q = p := by
  obtain ⟨q,hq,he⟩ := tri_surj hp
  exact ⟨q,⟨hq,he⟩,fun _ h => tri_inj h.1 hq (h.2.trans he.symm)⟩

theorem only_constants (hp : Poly n p) (c : ℝ) (he : op p = fun _ => c) :
    p = (fun _ => p 0) ∧ c = 0 := by
  have hv : p = fun _ => p 0 + c :=
    tri_inj hp (poly_const 0 _) (by rw [tri_const]; funext x; rw [tri,he])
  have hc : c = 0 := by linarith [show p 0 = p 0+c from congrFun hv 0]
  exact ⟨by simpa [hc] using hv, hc⟩

end Kasumi.Simplex

#print axioms Kasumi.Simplex.tri_const
#print axioms Kasumi.Simplex.tri_add
#print axioms Kasumi.Simplex.tri_sub
#print axioms Kasumi.Simplex.tri_scale
#print axioms Kasumi.Simplex.poly_tri
#print axioms Kasumi.Simplex.poly_remainder
#print axioms Kasumi.Simplex.tri_layer
#print axioms Kasumi.Simplex.diagonal_ne
#print axioms Kasumi.Simplex.tri_zero
#print axioms Kasumi.Simplex.tri_inj
#print axioms Kasumi.Simplex.tri_surj
#print axioms Kasumi.Simplex.tri_unique
#print axioms Kasumi.Simplex.only_constants
