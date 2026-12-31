import ImpactSurdBounds

/-! Short certificates of impossibility. Eliminate the unknown energy by pairing
a lower and an upper row, then bound the weighted sum on the whole price plane. -/
namespace Kasumi.Impact.Envelope.Surd

abbrev Cut (n : ℕ) := (Fin n × Fin n) ⊕ Bool

structure Obstruction (n : ℕ) where
  i : Cut n
  j : Cut n
  k : Cut n
  a : ℤ
  b : ℤ
  c : ℤ

variable {n : ℕ} {D t p q : ℤ}
  {data : List Receipt.Row} {l r : Fin data.length}

def plus (x y : Coeffs) : Coeffs := ⟨x.e+y.e,x.d+y.d,x.a+y.a,x.b+y.b,x.k+y.k⟩
def times (n : ℤ) (x : Coeffs) : Coeffs := ⟨n*x.e,n*x.d,n*x.a,n*x.b,n*x.k⟩

def clause (V : Quadratic.Side (Fin n) → Coeffs) : Cut n → Coeffs :=
  Sum.elim (fun ij => plus (V (.inl (ij.1,false))) (V (.inl (ij.2,true)))) (fun b => V (.inr b))

def combine (w : Obstruction n) (V : Quadratic.Side (Fin n) → Coeffs) :=
  plus (plus (times w.a (clause V w.i)) (times w.b (clause V w.j))) (times w.c (clause V w.k))

def contradictionTest (D t p q : ℤ) (data : List Receipt.Row) (l r : Fin data.length)
    (w : Obstruction data.length) : Bool :=
  let x := combine w (encode D t p q data l r)
  decide (0 < D ∧ 0 < t ∧ 0 < w.a ∧ 0 < w.b ∧ 0 < w.c ∧
    x.d = 0 ∧ 0 < x.k ∧ x.k*x.e + x.a*x.a + x.b*x.b ≤ 0)

noncomputable def polynomial (v : Coeffs) (u : ℝ) (r : Quote) :=
  v.e + 2*(v.d:ℝ)*u + 2*(v.a:ℝ)*r.1 + 2*(v.b:ℝ)*r.2 - (v.k:ℝ)*Quadratic.normSq r

variable {x y : Coeffs} {u : ℝ} {z : Quote}

theorem polynomial_eval {a : Quadratic.Row} (h : Encodes D x a) :
    polynomial x u z = 2*(D:ℝ)^3 * Quadratic.eval a u z := by
  rw [polynomial,h.e,h.d,h.a,h.b,h.k,Quadratic.eval]
  ring

theorem plus_pos (hx : 0 < polynomial x u z) (hy : 0 < polynomial y u z) :
    0 < polynomial (plus x y) u z := by
  simp only [polynomial,plus,Int.cast_add] at *
  linear_combination hx + hy

theorem times_pos {m : ℤ} (hm : 0 < m) (hx : 0 < polynomial x u z) :
    0 < polynomial (times m x) u z := by
  have hp : 0 < (m:ℝ) := Int.cast_pos.mpr hm
  simp only [polynomial,times,Int.cast_mul] at *
  linear_combination (m:ℝ) * hx

theorem clause_pos {V : Quadratic.Side (Fin n) → Coeffs}
    (h : ∀ i, 0 < polynomial (V i) u z) (j : Cut n) :
    0 < polynomial (clause V j) u z := by
  rcases j with ⟨i,j⟩|b
  · exact plus_pos (h (.inl (i,false))) (h (.inl (j,true)))
  exact h (.inr b)

theorem excluded (hd : x.d = 0) (hk : 0 < x.k) (he : x.k*x.e + x.a*x.a + x.b*x.b ≤ 0)
    (h : 0 < polynomial x u z) : False := by
  have hk' : 0 < (x.k:ℝ) := Int.cast_pos.mpr hk
  have hb : (x.k:ℝ)*x.e + (x.a:ℝ)*x.a + (x.b:ℝ)*x.b ≤ 0 := by exact_mod_cast he
  have hp := mul_pos hk' h
  rw [polynomial,hd,Int.cast_zero,Quadratic.normSq] at hp
  linarith only [hp,hb,sq_nonneg ((x.k:ℝ)*z.1-x.a),sq_nonneg ((x.k:ℝ)*z.2-x.b)]

theorem rejects {w : Obstruction data.length}
    (htest : contradictionTest D t p q data l r w = true) (hu : CappedCheck.hidden data l r = true) :
    let A := Receipt.table D data
    ¬ ∃ F, Quadratic.screened (Receipt.value D t) (target A l r) (Receipt.value D p)
      (Receipt.value D q) F ∧ Reads A F := by
  simp only [contradictionTest,decide_eq_true_eq] at htest
  obtain ⟨hD,ht,ha,hb,hc,hd,hk,he⟩ := htest
  dsimp only
  rintro ⟨F,hF,hr⟩
  obtain ⟨z,hz⟩ := Quadratic.sensor_enter (Receipt.value_pos hD ht)
    (τ := (Receipt.table D data r).τ) (σ := (Receipt.table D data l).s)
    (CappedCheck.away hD hu) hF hr
  have hh (i) : 0 < polynomial (encode D t p q data l r i)
      (F (target (Receipt.table D data) l r)) z := by
    rw [polynomial_eval (encode_sound hD t p q data l r i)]
    exact mul_pos (by have h0 : 0 < (D:ℝ) := Int.cast_pos.mpr hD; positivity) (hz i)
  exact excluded hd hk he (plus_pos (plus_pos (times_pos ha (clause_pos hh w.i))
      (times_pos hb (clause_pos hh w.j))) (times_pos hc (clause_pos hh w.k)))

end Kasumi.Impact.Envelope.Surd
#print axioms Kasumi.Impact.Envelope.Surd.polynomial_eval
#print axioms Kasumi.Impact.Envelope.Surd.plus_pos
#print axioms Kasumi.Impact.Envelope.Surd.times_pos
#print axioms Kasumi.Impact.Envelope.Surd.clause_pos
#print axioms Kasumi.Impact.Envelope.Surd.excluded
#print axioms Kasumi.Impact.Envelope.Surd.rejects
