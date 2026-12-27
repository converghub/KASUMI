import SimplexTraceControls

/-! Face products before the common RT shift and symmetrization.
The first two positions encode the quadratic velocity and the remaining
positions carry one or two tangent columns. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]


abbrev PairData (I : Type) := Side I → Side I → I → ℤ
def DoubleData (u : Field I) (V : PairData I) (t : ℝ) :=
  ∀ f g i, (V f g i : ℝ) = t * edgeControl u f g i

def dotControl (e : Labels I) (V : PairData I) (B : I → ℤ) (f g : Side I) :=
  ∑ i, B i * V (e f) (e g) i

def traceQuadratic (e : Labels I) (V : PairData I) (B : I → ℤ) (x : Pt I) :=
  ∑ f, bary f x * ∑ g, bary g x * (dotControl e V B f g : ℝ)

def traceTerms2 (e : Labels Plane) (V : PairData Plane) (J : Corners Plane ℤ)
    (w : Fin 3 → Side Plane) := dotControl e V (rotated (localInt J e) (w 2)) (w 0) (w 1)

def traceTerms3 (e : Labels Space) (V : PairData Space) (J : Corners Space ℤ)
    (w : Fin 4 → Side Space) := dotControl e V (products (localInt J e) (w 2,w 3)) (w 0) (w 1)

theorem trace_contraction {u : Field I} {V : PairData I} {t : ℝ}
    (hu : ∀ i, Poly 2 (u i)) (hV : DoubleData u V t)
    (e : Labels I) (B : I → ℤ) (x : Pt I) :
    traceQuadratic e V B x = ∑ i, (B i : ℝ) * (2*t*u i (remap e x)) := by
  have h (f g : Side I) : (dotControl e V B f g : ℝ) =
      ∑ i, (B i : ℝ) * (t * edgeControl u (e f) (e g) i) := by
    unfold DoubleData at hV
    simp only [dotControl,Int.cast_sum,Int.cast_mul,hV]
  have he (f : Side I) : bary f x * ∑ g, bary g x * (dotControl e V B f g : ℝ) =
      ∑ i, bary f x * ∑ g, bary g x * ((B i : ℝ) * (t * edgeControl u (e f) (e g) i)) := by
    simp only [h,mul_sum]
    exact sum_comm
  rw [traceQuadratic]
  simp only [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm 2 t,mul_assoc t,twice_local hu e]
  simp only [mul_sum]
  exact sum_congr rfl fun f _ => sum_congr rfl fun g _ => by ring

def traceOrder3 (B : Type) : B × (B × B) ≃ (Fin 3 → B) where
  toFun p := ![p.2.1,p.2.2,p.1]
  invFun w := (w 2,w 0,w 1)
  left_inv _ := rfl
  right_inv w := by funext i; fin_cases i <;> rfl

def traceOrder4 (B : Type) : (B × B) × (B × B) ≃ (Fin 4 → B) where
  toFun p := ![p.2.1,p.2.2,p.1.1,p.1.2]
  invFun w := ((w 2,w 3),w 0,w 1)
  left_inv _ := rfl
  right_inv w := by funext i; fin_cases i <;> rfl

theorem expand_trace2 (e : Labels Plane) (V : PairData Plane) (J : Corners Plane ℤ)
    (x : Pt Plane) :
    traceBlend (traceTerms2 e V J) x =
      ∑ r, bary r x * traceQuadratic e V (rotated (localInt J e) r) x := by
  rw [traceBlend,← Equiv.sum_comp (traceOrder3 _),Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type,traceQuadratic,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  simp [traceWeight,Fin.prod_univ_three,traceOrder3,traceTerms2]
  ring

theorem expand_trace3 (e : Labels Space) (V : PairData Space) (J : Corners Space ℤ)
    (x : Pt Space) :
    traceBlend (traceTerms3 e V J) x =
      ∑ r : Side Space × Side Space, bary r.1 x * bary r.2 x *
        traceQuadratic e V (products (localInt J e) r) x := by
  rw [traceBlend,← Equiv.sum_comp (traceOrder4 _),Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type,traceQuadratic,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  simp [traceWeight,Fin.prod_univ_four,traceOrder4,traceTerms3]
  ring

end Kasumi.Simplex

#print axioms Kasumi.Simplex.trace_contraction
#print axioms Kasumi.Simplex.expand_trace2
#print axioms Kasumi.Simplex.expand_trace3
