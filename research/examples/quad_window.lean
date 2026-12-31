import quad_window_factor

/-! A laboratory test with rational values and a Lipschitz time derivative.
The factors are cut off before multiplying, including at the two end times. -/
noncomputable section

namespace Kasumi.Drive.Window
open General Coupled Set Metric MeasureTheory Quadrature

/-- Coordinates 0 to 3 are time, axial position and the two transverse positions. -/
def test (R : ℝ) (p : X) := ∏ i : Fin 4, bump R (p i)

def spatial (R : ℝ) (p : X) := bump R (p 1) * bump R (p 2) * bump R (p 3)

variable {R : ℝ}

theorem product_form (R : ℝ) :
    test R = fun p => bump R (p 0) * spatial R p := by
  funext p
  simp only [test, Fin.prod_univ_four, spatial, mul_assoc]

theorem test_smooth (R : ℝ) : ContDiff ℝ 1 (test R) := by
  have h (i : Slot) : ContDiff ℝ 1 (fun p : X => bump R (p i)) :=
    (bump_smooth R).comp (contDiff_apply ℝ ℝ i)
  rw [product_form]
  exact (h 0).mul (((h 1).mul (h 2)).mul (h 3))

theorem test_dx (R : ℝ) (p : X) : dx 0 (test R) p = rate R (p 0) * spatial R p := by
  have h (i : Slot) := (bump_deriv R (p i)).comp_hasFDerivAt p (hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : Slot => ℝ) i p)
  rw [dx,product_form]
  erw [((h 0).mul (((h 1).mul (h 2)).mul (h 3))).fderiv]
  simp [basis,Pi.single_apply,spatial,mul_comm]

theorem spatial_bound (R : ℝ) (p : X) : |spatial R p| ≤ 1 := by
  simp only [spatial, abs_mul]
  exact mul_le_one₀ (mul_le_one₀ (bump_bound _ _) (abs_nonneg _) (bump_bound _ _))
    (abs_nonneg _) (bump_bound _ _)

theorem test_bound (R : ℝ) (p : X) : |test R p| ≤ 1 := by
  rw [product_form,abs_mul]
  exact mul_le_one₀ (bump_bound _ _) (abs_nonneg _) (spatial_bound _ _)

theorem test_origin (R : ℝ) : test R 0 = 1 := by
  simp [test, bump]

theorem supported (hr : 0 < R) : tsupport (test R) ⊆ closedBall 0 R := by
  refine closure_minimal ?_ isClosed_closedBall
  intro p hp
  rw [mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg hr.le).mpr
  intro i
  rw [Real.norm_eq_abs]
  by_contra! h
  exact hp (Finset.prod_eq_zero (Finset.mem_univ i) (bump_vanish hr h.le))

theorem admissible (hr : 0 < R) : Test univ (test R) :=
  ⟨test_smooth _,(isCompact_closedBall _ R).of_isClosed_subset
    (isClosed_tsupport _) (supported hr),subset_univ _⟩

theorem difference {x y u v A B : ℝ} (hx : |x| ≤ A) (hv : |v| ≤ B) :
    |x*u - y*v| ≤ A*|u-v| + |x-y| * B := by
  rw [show x*u-y*v = x*(u-v)+(x-y)*v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

theorem factor_slope (hr : 0 < R) (p q : X) (i : Slot) :
    |bump R (p i) - bump R (q i)| ≤ 8/(5*R) * dist p q := by
  apply (bump_slope hr _ _).trans
  rw [← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist _ _ _) (by positivity)

theorem spatial_slope (hr : 0 < R) (p q : X) :
    |spatial R p - spatial R q| ≤ 24/(5*R) * dist p q := by
  have h := difference (bump_bound R (p 1)) (y:=bump R (q 1))
    (u:=bump R (p 2)) (bump_bound R (q 2))
  have h₂ := (show |bump R (p 1) * bump R (p 2)| ≤ 1 by
    rw [abs_mul]; exact mul_le_one₀ (bump_bound _ _) (abs_nonneg _) (bump_bound _ _))
  unfold spatial
  refine (difference h₂ (bump_bound _ _)).trans ?_
  rw [show 24/(5*R)=3*(8/(5*R)) by ring]
  linarith only [h,factor_slope hr p q 1,factor_slope hr p q 2,factor_slope hr p q 3]

theorem test_slope (hr : 0 < R) (p q : X) :
    |test R p - test R q| ≤ 32/(5*R) * dist p q := by
  rw [product_form]
  refine (difference (bump_bound _ _) (spatial_bound _ _)).trans ?_
  have h := spatial_slope hr p q
  rw [show 32/(5*R)=4*(8/(5*R)) by ring]
  rw [show 24/(5*R)=3*(8/(5*R)) by ring] at h
  linarith only [h,factor_slope hr p q 0]

theorem envelope_small (hr : 0 < R) : Heating.Envelope (test R) 1 (32/(5*R)) := by
  refine ⟨admissible hr, test_bound _, fun x => ?_⟩
  let K : NNReal := ⟨32/(5*R),by positivity⟩
  have h : LipschitzWith K (test R) := by
    refine lipschitzWith_iff_dist_le_mul.mpr (fun p q => ?_)
    rw [Real.dist_eq]
    exact test_slope hr _ _
  exact norm_fderiv_le_of_lipschitz ℝ h

theorem envelope (hr : 0 < R) : Heating.Envelope (test R) 1 (16/R) := by
  refine ⟨admissible hr, test_bound _, fun x => ((envelope_small hr).gradient x).trans ?_⟩
  exact (div_le_div_iff₀ (by positivity) hr).mpr (by linarith)

theorem time_slope_small (hr : 0 < R) (p q : X) :
    |dx 0 (test R) p - dx 0 (test R) q| ≤ 392/(25*R^2) * dist p q := by
  rw [test_dx,test_dx]
  refine (difference (rate_bound hr _) (spatial_bound _ _)).trans ?_
  have ht := rate_slope hr (p 0) (q 0)
  rw [← Real.dist_eq (p 0) (q 0)] at ht
  have k := ht.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist p q 0) (by positivity))
  refine (add_le_add (mul_le_mul_of_nonneg_left (spatial_slope hr p q) (by positivity : 0 ≤ 8/(5*R)))
    (mul_le_mul_of_nonneg_right k zero_le_one)).trans_eq ?_
  ring

theorem time_slope (hr : 0 < R) (p q : X) :
    |dx 0 (test R) p - dx 0 (test R) q| ≤ 68/R^2 * dist p q := by
  refine (time_slope_small hr p q).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [sq_nonneg R])

def bumpQ (R t : ℚ) := (max 0 (1-(t/R)^2))^2

def rateQ (R t : ℚ) := -(4/R) * (t/R) * max 0 (1-(t/R)^2)

def testQ (R : ℚ) (p : Fin 4 → ℚ) := ∏ i : Fin 4, bumpQ R (p i)

def timeQ (R : ℚ) (p : Fin 4 → ℚ) :=
  rateQ R (p 0) * (bumpQ R (p 1) * bumpQ R (p 2) * bumpQ R (p 3))

theorem cast_bump (r t : ℚ) : (bumpQ r t : ℝ) = bump r t := by
  simp [bumpQ,bump]

theorem cast_rate (r t : ℚ) : (rateQ r t : ℝ) = rate r t := by
  simp [rateQ,rate]

theorem cast_test (r : ℚ) (p : Fin 4 → ℚ) :
    (testQ r p : ℝ) = test r (toSpace p) := by
  simp [testQ,test,Fin.prod_univ_four,cast_bump,toSpace]

theorem cast_time (r : ℚ) (p : Fin 4 → ℚ) :
    (timeQ r p : ℝ) = dx 0 (test r) (toSpace p) := by
  simp [test_dx,timeQ,spatial,cast_rate,cast_bump,toSpace]

end Kasumi.Drive.Window

#print axioms Kasumi.Drive.Window.product_form
#print axioms Kasumi.Drive.Window.test_smooth
#print axioms Kasumi.Drive.Window.test_dx
#print axioms Kasumi.Drive.Window.spatial_bound
#print axioms Kasumi.Drive.Window.test_bound
#print axioms Kasumi.Drive.Window.test_origin
#print axioms Kasumi.Drive.Window.supported
#print axioms Kasumi.Drive.Window.admissible
#print axioms Kasumi.Drive.Window.difference
#print axioms Kasumi.Drive.Window.factor_slope
#print axioms Kasumi.Drive.Window.spatial_slope
#print axioms Kasumi.Drive.Window.test_slope
#print axioms Kasumi.Drive.Window.envelope_small
#print axioms Kasumi.Drive.Window.envelope
#print axioms Kasumi.Drive.Window.time_slope_small
#print axioms Kasumi.Drive.Window.time_slope
#print axioms Kasumi.Drive.Window.cast_bump
#print axioms Kasumi.Drive.Window.cast_rate
#print axioms Kasumi.Drive.Window.cast_test
#print axioms Kasumi.Drive.Window.cast_time
