import SimplexTriangle

/-! The constant slot defines a linear functional. Its simplex moment
formula and compatibility with numerical face integration are derived
later. All identities involving the chosen potential require polynomial data. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open Classical in
def potential (p : Scalar I) : Scalar I :=
  if h : ∃ q, (∃ n, Poly n q) ∧ tri q = p then h.choose else 0

def avg (p : Scalar I) := potential p 0

variable {n m : ℕ} {p q : Scalar I}

theorem potential_eq (hq : Poly n q) (he : tri q = p) : potential p = q := by
  have h : ∃ u, (∃ k, Poly k u) ∧ tri u = p := ⟨q,⟨n,hq⟩,he⟩
  rw [potential,dif_pos h]
  obtain ⟨_,hu⟩ := h.choose_spec.1
  exact tri_inj hu hq (h.choose_spec.2.trans he.symm)

theorem potential_solves (hp : Poly n p) : Poly n (potential p) ∧ tri (potential p) = p := by
  obtain ⟨q,hq,he⟩ := tri_surj hp
  rw [potential_eq hq he]
  exact ⟨hq,he⟩

theorem avg_const (c : ℝ) : avg (fun _ : Pt I => c) = c := by
  rw [avg,potential_eq (poly_const 0 c) (tri_const _)]

theorem avg_add (hp : Poly n p) (hq : Poly m q) :
    avg (fun x => p x + q x) = avg p + avg q := by
  obtain ⟨h₁,e₁⟩ := potential_solves hp
  obtain ⟨h₂,e₂⟩ := potential_solves hq
  have h := (poly_mono h₁ (le_max_left n m)).add (poly_mono h₂ (le_max_right n m))
  rw [avg,potential_eq h (by rw [tri_add h₁ h₂,e₁,e₂])]
  rfl

theorem avg_sub (hp : Poly n p) (hq : Poly m q) :
    avg (fun x => p x - q x) = avg p - avg q := by
  obtain ⟨h₁,e₁⟩ := potential_solves hp
  obtain ⟨h₂,e₂⟩ := potential_solves hq
  have h := poly_sub (poly_mono h₁ (le_max_left n m)) (poly_mono h₂ (le_max_right n m))
  rw [avg,potential_eq h (by rw [tri_sub h₁ h₂,e₁,e₂])]
  rfl

theorem avg_scale (hp : Poly n p) (c : ℝ) :
    avg (fun x => c * p x) = c * avg p := by
  obtain ⟨h,e⟩ := potential_solves hp
  rw [avg,potential_eq (h.scale c) (by rw [tri_scale h,e])]
  rfl

theorem avg_sum {α : Type} (s : Finset α) {p : α → Scalar I}
    (h : ∀ i ∈ s, Poly n (p i)) : avg (fun x => ∑ i ∈ s, p i x) = ∑ i ∈ s, avg (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert a s ha ih =>
    have hs (i) (hi : i ∈ s) := h i (mem_insert_of_mem hi)
    simp only [sum_insert ha]
    rw [avg_add (h a (mem_insert_self _ _)) (poly_sum s hs),ih hs]

theorem avg_tri (hp : Poly n p) : avg (tri p) = p 0 := by
  rw [avg,potential_eq hp rfl]

theorem avg_op (hp : Poly n p) : avg (op p) = 0 := by
  have he := avg_tri hp
  change avg (fun x => p 0 + op p x) = _ at he
  rw [avg_add (poly_const 0 _) (poly_op hp),avg_const] at he
  exact add_eq_left.mp he

theorem bubble_remains (hp : Poly n p) (x : Pt I) :
    p x + divergence (bubble (potential p)) x = avg p := by
  have he := congrFun (potential_solves hp).2 x
  rw [tri,op] at he
  unfold avg
  linarith

theorem bubble_iff (hp : Poly n p) :
    (∃ q, Poly n q ∧ ∀ x, p x + divergence (bubble q) x = 0) ↔ avg p = 0 := by
  constructor
  · rintro ⟨q,hq,he⟩
    have hf : p = op q := funext fun x => eq_neg_of_add_eq_zero_left (he x)
    rw [hf,avg_op hq]
  · intro h
    exact ⟨_,(potential_solves hp).1,fun x => (bubble_remains hp x).trans h⟩

theorem potential_unique (hq : Poly m q)
    (h : ∀ x, p x + divergence (bubble q) x = avg p) :
    (fun x => q x - q 0) = (fun x => potential p x - avg p) := by
  have hd := poly_sub hq (poly_const _ (q 0))
  have hq' := hd.add (poly_const _ (avg p))
  have he : tri (fun x => q x - q 0 + avg p) = p := by
    funext x
    simp only [tri,op_add hd (poly_const m _),op_sub hq (poly_const m _),op_const]
    unfold op
    linarith [h x]
  rw [potential_eq hq' he]
  funext x; ring

end Kasumi.Simplex

#print axioms Kasumi.Simplex.potential_eq
#print axioms Kasumi.Simplex.potential_solves
#print axioms Kasumi.Simplex.avg_const
#print axioms Kasumi.Simplex.avg_add
#print axioms Kasumi.Simplex.avg_sub
#print axioms Kasumi.Simplex.avg_scale
#print axioms Kasumi.Simplex.avg_sum
#print axioms Kasumi.Simplex.avg_tri
#print axioms Kasumi.Simplex.avg_op
#print axioms Kasumi.Simplex.bubble_remains
#print axioms Kasumi.Simplex.bubble_iff
#print axioms Kasumi.Simplex.potential_unique
