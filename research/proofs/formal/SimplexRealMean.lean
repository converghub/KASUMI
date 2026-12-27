import SimplexIntegral
import SimplexInverse

/-! Identification of the algebraic constant with the normalized
geometric volume mean in dimensions two and three. Both are genuine
iterated interval integrals over the closed reference simplex. -/
noncomputable section
namespace Kasumi.Simplex
open Finset intervalIntegral

variable {n : ℕ}

def ySlice (p : Scalar Plane) (x : ℝ) := ∫ y in (0 : ℝ)..(1-x), p ![x,y]
def integral2 (p : Scalar Plane) := ∫ x in (0 : ℝ)..1, ySlice p x

def zSlice (p : Scalar Space) (x y : ℝ) := ∫ z in (0 : ℝ)..(1-x-y), p ![x,y,z]
def yzSlice (p : Scalar Space) (x : ℝ) := ∫ y in (0 : ℝ)..(1-x), zSlice p x y
def integral3 (p : Scalar Space) := ∫ x in (0 : ℝ)..1, yzSlice p x

theorem y_continuous {p : Scalar Plane} (hp : Poly n p) (x : ℝ) :
    Continuous (fun y => p ![x,y]) := by
  apply (poly_contDiff hp).continuous.comp (f := fun y => ![x,y])
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> simp [continuous_const,continuous_id']

theorem z_continuous {p : Scalar Space} (hp : Poly n p) (x y : ℝ) :
    Continuous (fun z => p ![x,y,z]) := by
  apply (poly_contDiff hp).continuous.comp (f := fun z => ![x,y,z])
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> simp [continuous_const,continuous_id']

theorem ySlice_add {p q : Scalar Plane} (hp : Poly n p) (hq : Poly n q) (x : ℝ) :
    ySlice (fun y => p y + q y) x = ySlice p x + ySlice q x :=
  integral_add ((y_continuous hp x).intervalIntegrable _ _)
    ((y_continuous hq x).intervalIntegrable _ _)

theorem ySlice_scale (p : Scalar Plane) (s x : ℝ) :
    ySlice (fun y => s * p y) x = s * ySlice p x :=
  integral_const_mul _ _

theorem ySlice_cont {p : Scalar Plane} (hp : Poly n p) : Continuous (ySlice p) := by
  induction hp with
  | term a _ =>
    have he (x : ℝ) :
        ySlice (mon a) x = x^(a 0) * ((1-x)^(a 1+1)/((a 1 : ℝ)+1)) := by
      simp [ySlice,mon,Fin.prod_univ_two,integral_const_mul,integrate_power]
    simp_rw [funext he]
    continuity
  | @add p q h₁ h₂ ih₁ ih₂ =>
    rw [funext (ySlice_add h₁ h₂)]
    exact ih₁.add ih₂
  | @scale c p _ ih =>
    rw [funext (ySlice_scale p c)]
    exact continuous_const.mul ih

theorem avg_real2 {p : Scalar Plane} (hp : Poly n p) : avg p = fact 2 * integral2 p := by
  induction hp with
  | term a _ =>
    rw [avg_monomial]
    have he : integral2 (mon a) = fact (a 0) * fact (a 1) / fact (2 + a 0 + a 1) := by
      simp only [integral2,ySlice,mon,Fin.prod_univ_two]
      exact integrate_two _ _
    rw [he]
    simp [moment,Plane,numerator,Fin.prod_univ_two,line_total,add_assoc]
    ring
  | @add p q h₁ h₂ ih₁ ih₂ =>
    rw [avg_add h₁ h₂,ih₁,ih₂]
    unfold integral2
    rw [funext (ySlice_add h₁ h₂),integral_add ((ySlice_cont h₁).intervalIntegrable _ _)
      ((ySlice_cont h₂).intervalIntegrable _ _),mul_add]
  | @scale c p h ih =>
    rw [avg_scale h,ih]
    unfold integral2
    rw [funext (ySlice_scale p c),integral_const_mul,mul_left_comm]

theorem zSlice_add {p q : Scalar Space} (hp : Poly n p) (hq : Poly n q) (x y : ℝ) :
    zSlice (fun z => p z + q z) x y = zSlice p x y + zSlice q x y :=
  integral_add ((z_continuous hp x y).intervalIntegrable _ _)
    ((z_continuous hq x y).intervalIntegrable _ _)

theorem zSlice_scale (p : Scalar Space) (s x y : ℝ) :
    zSlice (fun z => s * p z) x y = s * zSlice p x y :=
  integral_const_mul _ _

theorem zSlice_cont {p : Scalar Space} (hp : Poly n p) (x : ℝ) : Continuous (zSlice p x) := by
  induction hp with
  | term a _ =>
    have he (y : ℝ) :
        zSlice (mon a) x y = x^(a 0) * y^(a 1) * ((1-x-y)^(a 2+1)/((a 2 : ℝ)+1)) := by
      simp [zSlice,mon,Fin.prod_univ_three,integral_const_mul,integrate_power,← mul_assoc]
    rw [funext he]
    continuity
  | add h₁ h₂ ih₁ ih₂ =>
    rw [funext (zSlice_add h₁ h₂ x)]
    exact ih₁.add ih₂
  | @scale c p _ ih =>
    rw [funext (zSlice_scale p c x)]
    exact continuous_const.mul ih

theorem yzSlice_add {p q : Scalar Space} (hp : Poly n p) (hq : Poly n q) (x : ℝ) :
    yzSlice (fun z => p z + q z) x = yzSlice p x + yzSlice q x := by
  unfold yzSlice
  rw [funext (zSlice_add hp hq x)]
  exact integral_add ((zSlice_cont hp x).intervalIntegrable _ _)
    ((zSlice_cont hq x).intervalIntegrable _ _)

theorem yzSlice_scale (p : Scalar Space) (s x : ℝ) :
    yzSlice (fun z => s * p z) x = s * yzSlice p x := by
  unfold yzSlice
  rw [funext (zSlice_scale p s x),integral_const_mul]

theorem yzSlice_cont {p : Scalar Space} (hp : Poly n p) : Continuous (yzSlice p) := by
  induction hp with
  | term a _ =>
    have he (x : ℝ) :
        yzSlice (mon a) x = x^(a 0) * ((1-x)^(a 1+a 2+2) *
        (fact (a 1)*fact (a 2)/fact (2+a 1+a 2))) := by
      rw [← integrate_two_cap]
      simp [yzSlice,zSlice,mon,Fin.prod_univ_three,mul_assoc,integral_const_mul]
    rw [funext he]
    continuity
  | add h₁ h₂ ih₁ ih₂ =>
    rw [funext (yzSlice_add h₁ h₂)]
    exact ih₁.add ih₂
  | @scale c p _ ih =>
    rw [funext (yzSlice_scale p c)]
    exact continuous_const.mul ih

theorem avg_real3 {p : Scalar Space} (hp : Poly n p) : avg p = fact 3 * integral3 p := by
  induction hp with
  | term a _ =>
    rw [avg_monomial]
    have he : integral3 (mon a) = fact (a 0) * fact (a 1) * fact (a 2) /
        fact (3 + a 0 + a 1 + a 2) := by
      simp only [integral3,yzSlice,zSlice,mon,Fin.prod_univ_three,mul_assoc]
      simpa only [mul_assoc] using integrate_three (a 0) (a 1) (a 2)
    rw [he]
    simp [moment,Space,numerator,Fin.prod_univ_three,area_total,add_assoc,mul_assoc]
    ring
  | @add p q h₁ h₂ ih₁ ih₂ =>
    rw [avg_add h₁ h₂,ih₁,ih₂]
    unfold integral3
    rw [funext (yzSlice_add h₁ h₂),integral_add ((yzSlice_cont h₁).intervalIntegrable _ _)
      ((yzSlice_cont h₂).intervalIntegrable _ _),mul_add]
  | @scale c p h ih =>
    rw [avg_scale h,ih]
    unfold integral3
    rw [funext (yzSlice_scale p c),integral_const_mul,mul_left_comm]

theorem eliminate2 {p : Scalar Plane} (hp : Poly n p) :
    (∃ q, Poly n q ∧ ∀ x, p x + divergence (bubble q) x = 0) ↔ integral2 p = 0 := by
  rw [bubble_iff hp,avg_real2 hp,mul_eq_zero]
  simp [fact_nonzero]

theorem eliminate3 {p : Scalar Space} (hp : Poly n p) :
    (∃ q, Poly n q ∧ ∀ x, p x + divergence (bubble q) x = 0) ↔ integral3 p = 0 := by
  rw [bubble_iff hp,avg_real3 hp,mul_eq_zero]
  simp [fact_nonzero]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.y_continuous
#print axioms Kasumi.Simplex.z_continuous
#print axioms Kasumi.Simplex.ySlice_add
#print axioms Kasumi.Simplex.ySlice_scale
#print axioms Kasumi.Simplex.ySlice_cont
#print axioms Kasumi.Simplex.avg_real2
#print axioms Kasumi.Simplex.zSlice_add
#print axioms Kasumi.Simplex.zSlice_scale
#print axioms Kasumi.Simplex.zSlice_cont
#print axioms Kasumi.Simplex.yzSlice_add
#print axioms Kasumi.Simplex.yzSlice_scale
#print axioms Kasumi.Simplex.yzSlice_cont
#print axioms Kasumi.Simplex.avg_real3
#print axioms Kasumi.Simplex.eliminate2
#print axioms Kasumi.Simplex.eliminate3
