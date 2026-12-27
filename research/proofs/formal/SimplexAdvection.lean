import SimplexVolume
import SimplexFourth
import SimplexFifth

/-! A skew advection form has a kinetic identity at any integration order.
Consistency on constants is a separate question. The latter requires exactness
for products on the faces, beyond exactness for the velocity flux alone. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n m k a b : ℕ} {v : Field I} {p q : Scalar I}

def carry (v : Field I) (p : Scalar I) (i : I) (x : Pt I) := v i x * p x
def advect (v : Field I) (p : Scalar I) (x : Pt I) := ∑ i, v i x * D i p x
def integrate (V : Volume I a) (p : Scalar I) := V.Q p / fact (Fintype.card I)
def flowTest (R : Rule I b) (v : Field I) (p : Scalar I) := incidence (rate R (carry v p))

def skew (V : Volume I a) (R : Rule I b) (v : Field I) (p q : Scalar I) :=
  (integrate V (fun x => p x * advect v q x) -
   integrate V (fun x => q x * advect v p x) +
   flowTest R v (fun x => p x*q x)) / 2

omit [DecidableEq I] in
theorem normal_carry (v : Field I) (p : Scalar I) (f : Side I) (x : Pt I) :
    normal (carry v p) f x = normal v f x * p x := by
  cases f <;> simp only [normal,carry,sum_mul,neg_mul]

omit [DecidableEq I] in
theorem poly_carry (hv : ∀ i, Poly n (v i)) (hp : Poly m p) (i : I) :
    Poly (n+m) (carry v p i) := poly_mul (hv i) hp

theorem carry_div (hv : ∀ i, Poly n (v i)) (hp : Poly m p) :
    divergence (carry v p) = fun x => divergence v x * p x + advect v p x := by
  funext x
  unfold carry
  simp only [divergence,D_mul (hv _) hp,sum_add_distrib,sum_mul,advect]

theorem carry_free (hv : ∀ i, Poly n (v i)) (hp : Poly m p) (hz : divergence v = fun _ => 0) :
    divergence (carry v p) = advect v p := by
  rw [carry_div hv hp,hz]
  simp

theorem carry_green [Nonempty I] (V : Volume I a) (R : Rule I b)
    (hv : ∀ i, Poly n (v i)) (hp : Poly m p) (hz : divergence v = fun _ => 0)
    (hV : n+m-1 ≤ a) (hR : n+m ≤ b) :
    integrate V (advect v p) = flowTest R v p := by
  have h₀ := poly_carry hv hp
  have he := flux_green R (fun i => poly_mono (h₀ i) hR)
  rw [carry_free hv hp hz] at he
  have hd := poly_divergence h₀
  rw [carry_free hv hp hz] at hd
  rw [integrate,volume_exact V (poly_mono hd hV),he,flowTest]
  field_simp [fact_nonzero]

theorem skew_energy (V : Volume I a) (R : Rule I b) (v : Field I) (p : Scalar I) :
    skew V R v p p = flowTest R v (fun x => p x ^ 2) / 2 := by
  simp [skew,pow_two]

theorem advect_constant (v : Field I) (c : ℝ) : advect v (fun _ => c) = fun _ => 0 := by
  funext x
  simp only [advect,(hasD_const _ _ _).der,mul_zero,sum_const_zero]

theorem skew_constant (V : Volume I a) (R : Rule I b) (v : Field I) (p : Scalar I) :
    skew V R v p (fun _ => 1) = (flowTest R v p - integrate V (advect v p)) / 2 := by
  have h : integrate V (fun _ => 0) = 0 := by
    change V.Q 0 / _ = 0
    rw [map_zero,zero_div]
  simp only [skew,advect_constant,mul_zero,mul_one,one_mul,h]
  ring

theorem consistent_constant [Nonempty I] (V : Volume I a) (R : Rule I b)
    (hv : ∀ i, Poly n (v i)) (hp : Poly m p) (hz : divergence v = fun _ => 0)
    (hV : n+m-1 ≤ a) (hR : n+m ≤ b) :
    skew V R v p (fun _ => 1) = 0 := by
  rw [skew_constant,carry_green V R hv hp hz hV hR,sub_self,zero_div]

theorem advect_product (v : Field I) (hp : Poly m p) (hq : Poly k q) :
    advect v (fun x => p x*q x) =
      fun x => p x * advect v q x + q x * advect v p x := by
  funext x
  simp only [advect,D_mul hp hq,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem consistent_skew [Nonempty I] (V : Volume I a) (R : Rule I b)
    (hv : ∀ i, Poly n (v i)) (hp : Poly m p) (hq : Poly k q)
    (hz : divergence v = fun _ => 0) (hV : n+(m+k)-1 ≤ a) (hR : n+(m+k) ≤ b) :
    skew V R v p q = integrate V (fun x => p x * advect v q x) := by
  let A : Scalar I := fun x => p x * advect v q x
  let B : Scalar I := fun x => q x * advect v p x
  have he := carry_green V R hv (poly_mul hp hq) hz hV hR
  rw [advect_product v hp hq] at he
  rw [skew,← he]
  change (V.Q A / _ - V.Q B / _ + V.Q (A+B) / _) / 2 = V.Q A / _
  rw [map_add]
  ring

theorem poly_updated {d : ℕ} (hv : ∀ i, Poly (d+1) (v i))
    (δ : Side I → ℝ) (c : Index I d → ℝ) (i : I) : Poly (d+1) (updated v δ c i) :=
  ((hv i).add (poly_mono (poly_rt δ i) (Nat.succ_le_succ (Nat.zero_le d)))).add
    (poly_bubble (poly_expansion c) i)

def planeVolume4 := areaVolume collapsed4 uniform4
def spaceVolume4 := spaceVolume height4 collapsed4 uniform4
def planeRule4 := edgeRule uniform4
def spaceRule4 := areaRule collapsed4 uniform4
def spaceRule5 := areaRule collapsed5 uniform5

theorem constant2 {w : Field Plane} {p : Scalar Plane}
    (hw : ∀ i, Poly 3 (w i)) (hp : Poly 2 p) (hz : divergence w = fun _ => 0) :
    skew planeVolume3 (edgeRule uniform3) w p (fun _ => 1) = 0 :=
  consistent_constant _ _ hw hp hz (by decide) (by decide)

theorem constant3 {w : Field Space} {p : Scalar Space}
    (hw : ∀ i, Poly 4 (w i)) (hp : Poly 2 p) (hz : divergence w = fun _ => 0) :
    skew spaceVolume3 spaceRule4 w p (fun _ => 1) = 0 :=
  consistent_constant _ _ hw hp hz (by decide) (by decide)

theorem consistent2 {w : Field Plane} {p q : Scalar Plane}
    (hw : ∀ i, Poly 3 (w i)) (hp : Poly 2 p) (hq : Poly 2 q) (hz : divergence w = fun _ => 0) :
    skew planeVolume4 planeRule4 w p q = integrate planeVolume4 (fun x => p x * advect w q x) :=
  consistent_skew _ _ hw hp hq hz (by decide) (by decide)

theorem consistent3 {w : Field Space} {p q : Scalar Space}
    (hw : ∀ i, Poly 4 (w i)) (hp : Poly 2 p) (hq : Poly 2 q) (hz : divergence w = fun _ => 0) :
    skew spaceVolume4 spaceRule5 w p q = integrate spaceVolume4 (fun x => p x * advect w q x) :=
  consistent_skew _ _ hw hp hq hz (by decide) (by decide)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.normal_carry
#print axioms Kasumi.Simplex.poly_carry
#print axioms Kasumi.Simplex.carry_div
#print axioms Kasumi.Simplex.carry_free
#print axioms Kasumi.Simplex.carry_green
#print axioms Kasumi.Simplex.skew_energy
#print axioms Kasumi.Simplex.advect_constant
#print axioms Kasumi.Simplex.skew_constant
#print axioms Kasumi.Simplex.consistent_constant
#print axioms Kasumi.Simplex.advect_product
#print axioms Kasumi.Simplex.consistent_skew
#print axioms Kasumi.Simplex.poly_updated
#print axioms Kasumi.Simplex.constant2
#print axioms Kasumi.Simplex.constant3
#print axioms Kasumi.Simplex.consistent2
#print axioms Kasumi.Simplex.consistent3
