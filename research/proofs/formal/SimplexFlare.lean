import SimplexAdvection

/-! A single curved tetrahedron, F=((1+a y)x,y,(1+a y)z), with
contravariant flux from the physical predictor (0,y²,0). All coordinate
faces have zero normal trace. The cap alone carries the prescribed
polynomial, and becomes the outlet of the one-cell graph. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

def flare (a : ℝ) (i : Space) (x : Pt Space) :=
  if i = 1 then x 1 else (1 + a*x 1) * x i

def testY (x : Pt Space) := x 1 ^ 2
def stream (i : Space) (x : Pt Space) := if i = 1 then testY x else 0
def pulled (a : ℝ) := applyMatrix (adj3 (flare a)) stream

theorem flare_degree (a : ℝ) (i : Space) : Poly 2 (flare a i) := by
  unfold flare
  by_cases hi : i = 1
  · simpa [flare,hi,coord] using poly_mono (poly_coord (1 : Space)) (show 1 ≤ 2 by decide)
  · have h := poly_mul ((poly_const 1 1).add ((poly_coord (1 : Space)).scale a)) (poly_coord i)
    simpa [flare,hi,coord] using h

theorem test_degree : Poly 2 testY := by
  unfold testY
  simpa [testY,pow_two,coord] using poly_mul (poly_coord (1 : Space)) (poly_coord (1 : Space))

theorem stream_degree (i : Space) : Poly 2 (stream i) := by
  unfold stream
  by_cases hi : i = 1
  · simpa [stream,hi] using test_degree
  · simpa [stream,hi] using poly_const (I := Space) 2 0

theorem pulled_degree (a : ℝ) (i : Space) : Poly 4 (pulled a i) :=
  poly_pull (geometry3 (flare_degree a)) stream_degree i

theorem flare_derivative (a : ℝ) (i j : Space) (x : Pt Space) :
    jac (flare a) i j x =
      if i = 1 then (if (1 : Space) = j then (1 : ℝ) else 0) else
        a * (if (1 : Space) = j then (1 : ℝ) else 0) * x i +
        (1+a*x 1) * (if i = j then (1 : ℝ) else 0) := by
  unfold jac flare
  by_cases hi : i = 1
  · simpa only [jac,flare,hi,if_true,coord] using (hasD_coord j 1 x).der
  · have h := ((hasD_const j 1 x).plus ((hasD_coord j 1 x).smul a)).times
      (hasD_coord j i x)
    simpa only [jac,flare,if_neg hi,coord,zero_add] using h.der

theorem flare_det (a : ℝ) (x : Pt Space) : det3 (flare a) x = (1+a*x 1)^2 := by
  simp [det3,Fin.sum_univ_three,adj3,crossGrad,minor,flare_derivative]
  ring

theorem flare_regular {a : ℝ} (ha : 0 ≤ a) {x : Pt Space} (hx : Inside x) :
    0 < det3 (flare a) x := by
  rw [flare_det]
  exact pow_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha (hx.1 _))) _

theorem pulled_values (a : ℝ) (x : Pt Space) :
    pulled a 0 x = -a * x 0 * (1+a*x 1) * x 1^2 ∧
    pulled a 1 x = (1+a*x 1)^2 * x 1^2 ∧
    pulled a 2 x = -a * x 2 * (1+a*x 1) * x 1^2 := by
  simp [pulled,applyMatrix,Fin.sum_univ_three,adj3,crossGrad,minor,flare_derivative,
    stream,testY]
  constructor <;> left <;> ring

theorem pulled_side (a : ℝ) (i : Space) {x : Pt Space} (hx : OnFace (some i) x) :
    normal (pulled a) (some i) x = 0 := by
  change x i = 0 at hx
  obtain ⟨h₀,h₁,h₂⟩ := pulled_values a x
  fin_cases i
  · change x 0 = 0 at hx; change -pulled a 0 x = 0; simp [h₀,hx]
  · change x 1 = 0 at hx; change -pulled a 1 x = 0; simp [h₁,hx]
  · change x 2 = 0 at hx; change -pulled a 2 x = 0; simp [h₂,hx]

theorem pulled_cap (a : ℝ) {x : Pt Space} (hx : OnFace none x) :
    normal (pulled a) none x = x 1^2 * (1+a*x 1) * (1-a+2*a*x 1) := by
  have hh : x 0+x 1+x 2 = 1 := by
    simpa only [slack,Fin.sum_univ_three] using (sub_eq_zero.mp
      (show slack x = 0 from hx)).symm
  obtain ⟨h₀,h₁,h₂⟩ := pulled_values a x
  simp only [normal,Fin.sum_univ_three,h₀,h₁,h₂]
  rw [show x 2 = 1-x 0-x 1 by linarith]
  ring

theorem pulled_rate {n : ℕ} (R : Rule Space n) (a : ℝ) (i : Space) :
    rate R (pulled a) (some i) = 0 := by
  rw [rate,R.localize _ _ (fun _ _ hx => pulled_side a i hx),zero_div]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.flare_degree
#print axioms Kasumi.Simplex.test_degree
#print axioms Kasumi.Simplex.stream_degree
#print axioms Kasumi.Simplex.pulled_degree
#print axioms Kasumi.Simplex.flare_derivative
#print axioms Kasumi.Simplex.flare_det
#print axioms Kasumi.Simplex.flare_regular
#print axioms Kasumi.Simplex.pulled_values
#print axioms Kasumi.Simplex.pulled_side
#print axioms Kasumi.Simplex.pulled_cap
#print axioms Kasumi.Simplex.pulled_rate
