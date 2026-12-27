import PencilJoint

/-! On the open pressure interval, require strict alternating derivatives only to a stated finite order. -/
noncomputable section
namespace Kasumi.Buried.Moment.Sparse
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {F G H J : ℝ → ℝ} {U : Finset ℝ} {R₀ R₁ : Finset ℕ} {c b₀ : ℕ → ℝ}

def alternating (a : Range) : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x ∈ Ioo a.lo a.hi, 0<f x
  | n+1, f => (∀ x ∈ Ioo a.lo a.hi, 0<f x) ∧
    ∃ g : ℝ → ℝ, alternating a n g ∧
      ∀ x ∈ Ioo a.lo a.hi, HasDerivAt f (-g x) x

theorem positive (hf : alternating a n F) {x : ℝ} (hx : x∈Ioo a.lo a.hi) : 0<F x := by
  cases n with
  | zero => exact hf x hx
  | succ n => exact hf.1 x hx

theorem shorten (hf : alternating a (n+1) F) : alternating a n F := by
  induction n generalizing F with
  | zero => exact hf.1
  | succ n ih =>
    obtain ⟨hp,g,hg,hd⟩ := hf
    exact ⟨hp,g,ih hg,hd⟩

theorem add (hf : alternating a n F) (hg : alternating a n G) :
    alternating a n (fun p => F p+G p) := by
  induction n generalizing F G with
  | zero => exact fun p hp => add_pos (hf p hp) (hg p hp)
  | succ n ih =>
    obtain ⟨hp,f,hf',df⟩ := hf
    obtain ⟨hq,g,hg',dg⟩ := hg
    refine ⟨fun p h => add_pos (hp p h) (hq p h),_,ih hf' hg',fun p h => ?_⟩
    simpa only [neg_add] using (df p h).add (dg p h)

theorem scale (hf : alternating a n F) (hd : 0<d) :
    alternating a n (fun p => d*F p) := by
  induction n generalizing F with
  | zero => exact fun p hp => mul_pos hd (hf p hp)
  | succ n ih =>
    obtain ⟨hp,f,hf',df⟩ := hf
    refine ⟨fun p h => mul_pos hd (hp p h),_,ih hf',fun p h => ?_⟩
    simpa only [neg_mul,mul_neg] using (df p h).const_mul d

theorem times (hf : alternating a n F) (hg : alternating a n G) :
    alternating a n (fun p => F p*G p) := by
  induction n generalizing F G with
  | zero => exact fun p hp => mul_pos (hf p hp) (hg p hp)
  | succ n ih =>
    have h₁ := shorten hf
    have h₂ := shorten hg
    obtain ⟨hp,f,hf',df⟩ := hf
    obtain ⟨hq,g,hg',dg⟩ := hg
    refine ⟨fun p h => mul_pos (hp p h) (hq p h),_,
      add (ih hf' h₂) (ih h₁ hg'),fun p h => ?_⟩
    simpa only [neg_mul,mul_neg,neg_add] using (df p h).mul (dg p h)

end Kasumi.Buried.Moment.Sparse
#print axioms Kasumi.Buried.Moment.Sparse.positive
#print axioms Kasumi.Buried.Moment.Sparse.shorten
#print axioms Kasumi.Buried.Moment.Sparse.add
#print axioms Kasumi.Buried.Moment.Sparse.scale
#print axioms Kasumi.Buried.Moment.Sparse.times
