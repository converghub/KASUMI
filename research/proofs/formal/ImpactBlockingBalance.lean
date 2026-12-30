import ImpactBlockingMinima

/-! Integer stationarity for the width objective. The three strictly positive
multipliers can have arbitrary common scale. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

open Receipt

variable {n : ℕ} {D t p q : ℤ} {data : List Receipt.Row} {l r : Fin data.length}

def factors (w : Surd.Obstruction n) : Weights (Surd.Cut n) :=
  ⟨w.i,w.j,w.k,w.a,w.b,w.c⟩

def xx (v : Trial) (x : Surd.Coeffs) := v.E*x.a-x.k*v.P
def yy (v : Trial) (x : Surd.Coeffs) := v.E*x.b-x.k*v.T

def moment (w : Surd.Obstruction n) (V : Surd.Cut n → Surd.Coeffs) (f : Surd.Coeffs → ℤ) :=
  w.a*f (V w.i)+w.b*f (V w.j)+w.c*f (V w.k)

def balance (V : Surd.Cut n → Surd.Coeffs) (v : Trial) (w : Surd.Obstruction n) :=
  decide (0 < w.a ∧ 0 < w.b ∧ 0 < w.c ∧
    score v (V w.i) = 0 ∧ score v (V w.j) = 0 ∧ score v (V w.k) = 0 ∧
    moment w V (xx v) = 0 ∧ moment w V (yy v) = 0)

variable {v : Trial} {w : Surd.Obstruction n} {V : Surd.Cut n → Surd.Coeffs}
  {Z : Surd.Cut n → Quadratic.Row}

theorem xx_real {x : Surd.Coeffs} {z : Quadratic.Row} (hv : 0 < v.E)
    (h : Surd.Encodes D x z) :
    (xx v x : ℝ) = (D:ℝ)^3*v.E*gx z (prices v) := by
  have he : 0 < (v.E:ℝ) := Int.cast_pos.mpr hv
  simp only [xx,gx,prices,value,Int.cast_sub,Int.cast_mul,h.a,h.k]
  field_simp
  ring

theorem yy_real {x : Surd.Coeffs} {z : Quadratic.Row} (hv : 0 < v.E)
    (h : Surd.Encodes D x z) :
    (yy v x : ℝ) = (D:ℝ)^3*v.E*gy z (prices v) := by
  have he : 0 < (v.E:ℝ) := Int.cast_pos.mpr hv
  simp only [yy,gy,prices,value,Int.cast_sub,Int.cast_mul,h.b,h.k]
  field_simp
  ring

theorem moment_iff (hD : 0 < D) (hv : 0 < v.E)
    {f : Surd.Coeffs → ℤ} {g : Quadratic.Row → Quote → ℝ}
    (h : ∀ i, (f (V i) : ℝ) = (D:ℝ)^3*v.E*g (Z i) (prices v)) :
    moment w V f = 0 ↔
      (w.a:ℝ)*g (Z w.i) (prices v)+(w.b:ℝ)*g (Z w.j) (prices v)+
        (w.c:ℝ)*g (Z w.k) (prices v) = 0 := by
  have hd : 0 < (D:ℝ) := Int.cast_pos.mpr hD
  have he : 0 < (v.E:ℝ) := Int.cast_pos.mpr hv
  have hp : 0 < (D:ℝ)^3*v.E := by positivity
  rw [← Int.cast_eq_zero (α := ℝ)]
  simp only [moment,Int.cast_add,Int.cast_mul,h]
  conv_rhs => rw [← mul_eq_zero_iff_right hp.ne']
  apply iff_of_eq
  congr 1
  ring

theorem balance_iff (hD : 0 < D) (hv : 0 < v.E)
    (h : ∀ i, Surd.Encodes D (V i) (Z i))
    (hf : Feasible Z (value v.E v.U) (prices v)) :
    balance V v w = true ↔ Stationary Z (value v.E v.U) (prices v) (factors w) := by
  rw [balance,decide_eq_true_eq,score_zero hD hv (h _),score_zero hD hv (h _),
    score_zero hD hv (h _),moment_iff (w := w) (g := gx) hD hv (fun i => xx_real hv (h i)),
    moment_iff (w := w) (g := gy) hD hv (fun i => yy_real hv (h i)),
    ← Int.cast_pos (R := ℝ),← Int.cast_pos (R := ℝ),← Int.cast_pos (R := ℝ)]
  constructor
  · rintro ⟨ha,hb,hc,hi,hj,hk,hx,hy⟩
    exact ⟨hf,ha,hb,hc,hi,hj,hk,hx,hy⟩
  intro hb
  exact ⟨hb.ha,hb.hb,hb.hc,hb.ei,hb.ej,hb.ek,hb.hx,hb.hy⟩

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.xx_real
#print axioms Kasumi.Impact.Envelope.Blocking.yy_real
#print axioms Kasumi.Impact.Envelope.Blocking.moment_iff
#print axioms Kasumi.Impact.Envelope.Blocking.balance_iff
