import HybridSharpGrid

/-! The least uniform same-order multiplier over nonnegative grids at prescribed total clock, with every equality case. -/
noncomputable section
namespace Kasumi.HybridSharp
open BuriedFV PressureBox InstrumentReview

variable {X : List ℝ} {m x y : ℝ} {n : ℕ}

def sole (X : List ℝ) (m : ℝ) : Prop :=
  ∃ A B, X=A++m::B ∧ (∀ x∈A, x=0) ∧ (∀ x∈B, x=0)

theorem all_zero {A : List ℝ} (h : ∀ x∈A, x=0) : A.sum=0 := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    rw [List.sum_cons,h x List.mem_cons_self,zero_add]
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem only_positive (w : Small X) (hm : m∈X) : X.sum=m ↔ sole X m := by
  constructor
  · intro he
    obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp hm
    have ha : ∀ x∈A, 0≤x := fun _ h => w.nonneg _ (List.mem_append.mpr (Or.inl h))
    have hb : ∀ x∈B, 0≤x := fun _ h =>
      w.nonneg _ (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h)))
    rw [List.sum_append,List.sum_cons] at he
    refine ⟨A,B,rfl,?_,?_⟩
    · intro x hx
      linarith only [he,ha x hx,List.single_le_sum ha _ hx,List.sum_nonneg hb]
    intro x hx
    linarith only [he,hb x hx,List.single_le_sum hb _ hx,List.sum_nonneg ha]
  rintro ⟨A,B,rfl,ha,hb⟩
  rw [List.sum_append,List.sum_cons,all_zero ha,all_zero hb,add_zero,zero_add]

theorem positive_gap (n : ℕ) (w : Small X) (ht : 0<X.sum) : 0<whole n X := by
  simpa only [zero_mul] using room n w ht ht.le

theorem single_grid (hx : 0<x) (hy : x≤1/14) : Small [x] := by
  exact ⟨by simpa using hx.le,by simpa using hy⟩

theorem sharp_ratio (w : Small X) (ht : 0<X.sum) (hn : 1≤n) (hm : m∈X) :
    cappedGap n m X / whole n X ≤ X.sum*|stepDiff n| ∧
    (cappedGap n m X / whole n X = X.sum*|stepDiff n| ↔ sole X m) := by
  rw [div_le_iff₀ (positive_gap n w ht),div_eq_iff (positive_gap n w ht).ne',
    ←only_positive w hm]
  exact sharp_grid n w ht hn hm

theorem fixed_best (hx : 0<x) (hu : x≤1/14) (hn : 1≤n) (y : ℝ) :
    (∀ X : List ℝ, Small X → X.sum=x → ∀ m∈X, (∀ t∈X, t≤m) →
      cappedGap n m X / whole n X ≤ y) ↔ x*|stepDiff n| ≤ y := by
  constructor
  · intro h
    have w := single_grid hx hu
    have ht : 0<([x]:List ℝ).sum := by simpa using hx
    have he := (sharp_ratio w ht hn List.mem_cons_self).2.mpr
      (show sole [x] x from ⟨[],[],rfl,by simp,by simp⟩)
    simpa using he.ge.trans (h [x] w (by simp) x List.mem_cons_self (by simp))
  intro h X w he m hm _
  have ht : 0<X.sum := by rwa [he]
  exact (sharp_ratio w ht hn hm).1.trans (by rwa [he])

theorem uniform_grid (w : Small X) (ht : 0<X.sum) (hn : 1≤n) (hm : m∈X) :
    cappedGap n m X / whole n X ≤ 2/3*X.sum := by
  apply (sharp_ratio w ht hn hm).1.trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (diff_bound hn) ht.le

theorem fixed_positive_orders (hx : 0<x) (hu : x≤1/14) (y : ℝ) :
    (∀ n : ℕ, 1≤n → ∀ X : List ℝ, Small X → X.sum=x → ∀ m∈X, (∀ t∈X, t≤m) →
      cappedGap n m X / whole n X ≤ y) ↔ 2/3*x ≤ y := by
  constructor
  · intro h
    have he : |stepDiff 1| = 2/3 := by norm_num [stepDiff,c]
    simpa only [he,mul_comm x] using (fixed_best hx hu (le_refl 1) y).mp (h 1 le_rfl)
  intro h _ hn X w he m hm _
  have ht : 0<X.sum := by rwa [he]
  exact (uniform_grid w ht hn hm).trans (by rwa [he])

end Kasumi.HybridSharp
#print axioms Kasumi.HybridSharp.all_zero
#print axioms Kasumi.HybridSharp.only_positive
#print axioms Kasumi.HybridSharp.positive_gap
#print axioms Kasumi.HybridSharp.single_grid
#print axioms Kasumi.HybridSharp.sharp_ratio
#print axioms Kasumi.HybridSharp.fixed_best
#print axioms Kasumi.HybridSharp.uniform_grid
#print axioms Kasumi.HybridSharp.fixed_positive_orders
