import SparseWeight

/-! A Rolle step consumes a measured degree, independently of its numerical value. -/
noncomputable section
namespace Kasumi.Buried.Moment.Sparse
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {F G H J : ℝ → ℝ} {U : Finset ℝ} {R₀ R₁ : Finset ℕ} {c b₀ : ℕ → ℝ}

def mix (o : ℝ) (I : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) (F : ℝ → ℝ) (v x : ℝ) :=
  (∑ i ∈ I, c i*(x-o)^(i-n))+v*F x

def lowered (c : ℕ → ℝ) (m i : ℕ) := c i*((i-m:ℕ):ℝ)

variable {o : ℝ} {m : ℕ} {v : ℝ} {I : Finset ℕ}

theorem peel (hm : ∀ i∈I, m ≤ i) (hn : n≤m) (hx : 0<x-o) :
    mix o I c m (fun z => F z/(z-o)^(m-n)) v x=mix o I c n F v x/(x-o)^(m-n) := by
  rw [mix,mix,add_div,Finset.sum_div,mul_div_assoc]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [show i-n=i-m+(m-n) by have := hm i hi;omega,pow_add,←mul_assoc,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hx.ne')]

theorem lower (m : ℕ) (hm : m∈I) (x : ℝ)
    (hd : HasDerivAt F (-G x) x) :
    HasDerivAt (mix o I c m F v)
      (mix o (I.erase m) (lowered c m) (m+1) G (-v) x) x := by
  have he : (∑ i ∈ I.erase m, lowered c m i*(x-o)^(i-(m+1)))=
      ∑ i ∈ I, c i*(((i-m:ℕ):ℝ)*(x-o)^(i-m-1)) := by
    have hh : (∑ i ∈ I.erase m, lowered c m i*(x-o)^(i-(m+1)))=
        ∑ i ∈ I, lowered c m i*(x-o)^(i-(m+1)) :=
      by rw [←Finset.add_sum_erase _ _ hm];simp [lowered]
    rw [hh]
    simp only [lowered,Nat.sub_sub,mul_assoc]
  unfold mix
  rw [he,neg_mul,←mul_neg]
  have hp (k : ℕ) : HasDerivAt (fun z => (z-o)^k) (k*(x-o)^(k-1)) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).sub_const o).pow k
  exact (HasDerivAt.sum (u:=I) (fun i _ =>
    (hp (i-m)).const_mul (c i))).add (hd.const_mul v)

end Kasumi.Buried.Moment.Sparse
#print axioms Kasumi.Buried.Moment.Sparse.peel
#print axioms Kasumi.Buried.Moment.Sparse.lower
