import ImpactGridBoxSecant

/-!
The divided difference is computed without subtracting rounded powers or dividing by
their argument gap. The width bound is n(n−1) times the per-step allowance.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket

variable {p n m l u i j : ℕ} {x y t cost : ℝ} {a b c d : Jet}

structure JetBand (p n : ℕ) (a b : Jet) (x y cost : ℝ) : Prop where
  first : PowerBand p n a.x b.x (x^n) cost
  second : PowerBand p n a.y b.y (y^n) cost
  lo : value p a.d ≤ divided x y n
  hi : divided x y n ≤ value p b.d
  limit : value p b.d ≤ n
  bound : value p b.d - value p a.d ≤ (n:ℝ)*(n-1)*cost

theorem product_estimate (ht : value p l ≤ t) (ht' : t ≤ value p u)
    (hd : value p u ≤ n) (hn : 0 < n)
    (hp : PowerBand p m i j (x^m) cost) :
    value p (times false p l i) ≤ t*x^m ∧
    t*x^m ≤ value p (times true p u j) ∧
    value p (times true p u j) ≤ n ∧
    value p (times true p u j) - value p (times false p l i) ≤
      value p u - value p l + (n:ℝ)*m*cost := by
  have ha := times_lower p l i
  have hb := times_upper p u j
  refine ⟨ha.1.trans (mul_le_mul ht hp.lower (value_nonneg _ _) ((value_nonneg _ _).trans ht)),
    (mul_le_mul ht' hp.upper ((value_nonneg _ _).trans hp.lower)
      (value_nonneg _ _)).trans hb.1, (bounded_product u hp.unit).trans hd, ?_⟩
  have x₀ := sub_nonneg.mpr (hp.lower.trans hp.upper)
  have t₀ := sub_nonneg.mpr (ht.trans ht')
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ti := mul_le_mul_of_nonneg_right hp.unit t₀
  have tj := mul_le_mul_of_nonneg_right ((ht.trans ht').trans hd) x₀
  have hcost := mul_le_mul_of_nonneg_left hp.gap (Nat.cast_nonneg n)
  have hround := mul_le_mul_of_nonneg_right hn' (tick_pos p).le
  linarith only [ti,tj,hcost,hround,ha.2,hb.2]

theorem jet_product (ha : JetBand p n a b x y cost) (hb : JetBand p m c d x y cost)
    (hn : 0 < n) (hm : 0 < m) :
    JetBand p (n+m) (pair false p a c) (pair true p b d) x y cost := by
  have h := product_estimate ha.lo ha.hi ha.limit hn hb.first
  have k := product_estimate hb.lo hb.hi hb.limit hm ha.second
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_add]
    exact band_mul ha.first hb.first
  · rw [pow_add]
    exact band_mul ha.second hb.second
  · rw [divided_add, mul_comm (y^n), pair, units_add]
    exact add_le_add h.1 k.1
  · rw [divided_add, mul_comm (y^n), pair, units_add]
    exact add_le_add h.2.1 k.2.1
  · rw [pair, units_add, Nat.cast_add]
    exact add_le_add h.2.2.1 k.2.2.1
  · rw [pair, pair, units_add, units_add, Nat.cast_add]
    linarith only [h.2.2.2,k.2.2.2,ha.bound,hb.bound]

theorem jet_base (hx : PowerBand p 1 a.x b.x x cost)
    (hy : PowerBand p 1 a.y b.y y cost) (ha : a.d = scale p) (hb : b.d = scale p) :
    JetBand p 1 a b x y cost := by
  refine ⟨by simpa using hx,by simpa using hy,?_,?_,?_,?_⟩ <;> simp [divided,ha,hb,value_scale]

theorem jet_valid (ha : JetBand p 1 a b x y cost) (k n : ℕ) (hn : 0 < n)
    (hk : n < 2^k) : JetBand p n (jet false p a k n) (jet true p b k n) x y cost := by
  induction k generalizing n with
  | zero => rw [pow_zero] at hk; omega
  | succ k ih =>
    rw [pow_succ] at hk
    by_cases he : n = 1
    · subst n
      simpa only [jet,Nat.one_ne_zero,↓reduceIte] using ha
    have hh : 0 < n/2 := by omega
    have h := ih (n/2) hh (by omega)
    have sq := jet_product h h hh hh
    have hn' : n ≠ 0 := hn.ne'
    by_cases hr : n % 2 = 0
    · have heq : n/2+n/2 = n := by omega
      rw [heq] at sq
      simpa only [jet,hn',he,hr,↓reduceIte] using sq
    · have odd := jet_product sq ha (Nat.add_pos_left hh _) Nat.one_pos
      have heq : n/2+n/2+1 = n := by omega
      rw [heq] at odd
      simpa only [jet,hn',he,hr,↓reduceIte] using odd

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.product_estimate
#print axioms Kasumi.Impact.Port.GridBox.jet_product
#print axioms Kasumi.Impact.Port.GridBox.jet_base
#print axioms Kasumi.Impact.Port.GridBox.jet_valid
