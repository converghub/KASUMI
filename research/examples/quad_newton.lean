import drive

/-! A dimensionless quadratic bound for Newton correction of the pressure and heat signal. -/
noncomputable section

namespace Kasumi.Drive.Refinement
open Set Metric

/-- The quotient after removing the double zero from the heat slope. -/
def reduced (x : ℝ) :=
  2*(x+1)^2 * (3*x^4 + 13*x^2 + 2) / (9*x^2*(x^2+2)^2)

def curvature (x : ℝ) :=
  let u := x-1
  2*(432*u + 2016*u^2 + 4216*u^3 + 5130*u^4 + 4116*u^5 + 2366*u^6 +
    1008*u^7 + 306*u^8 + 60*u^9 + 6*u^10)/(9*(x*(x^2+2))^3)

def dropRate (x : ℝ) :=
  let u := x-1
  Neg.neg (2*(48 + 220*u + 558*u^2 + 742*u^3 + 536*u^4 + 216*u^5 +
    50*u^6 + 6*u^7)/(9*(x*(x^2+2))^3))

variable {x y k : ℝ}

theorem reduced_eq (x : ℝ) : heatSlope x = (x-1)^2 * reduced x := by
  simp only [heatSlope,reduced]
  ring

set_option maxHeartbeats 800000 in
theorem heatSlope_derivative (hx : 1 ≤ x) : HasDerivAt heatSlope (curvature x) x := by
  have h : 0 < x := zero_lt_one.trans_le hx
  have a := hasDerivAt_id' x
  have b := a.pow 2
  have c := (((a.pow 4).const_mul 3).add (b.const_mul 13)).add_const 2
  have u := (((b.sub_const 1).pow 2).const_mul 2).mul c
  have v := (b.const_mul 9).mul ((b.add_const 2).pow 2)
  refine (u.div v (by dsimp; positivity)).congr_deriv ?_
  dsimp [curvature]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem reduced_derivative (hx : 1 ≤ x) : HasDerivAt reduced (dropRate x) x := by
  have h : 0 < x := zero_lt_one.trans_le hx
  have a := hasDerivAt_id' x
  have b := a.pow 2
  have c := (((a.pow 4).const_mul 3).add (b.const_mul 13)).add_const 2
  have u := (((a.add_const 1).pow 2).const_mul 2).mul c
  have v := (b.const_mul 9).mul ((b.add_const 2).pow 2)
  refine (u.div v (by dsimp; positivity)).congr_deriv ?_
  dsimp [dropRate]
  field_simp
  ring

theorem slope_mono : MonotoneOn heatSlope (Ici 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun _ hx => (heatSlope_derivative hx).continuousAt.continuousWithinAt)
    (fun _ hx => (heatSlope_derivative (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have g := mem_Ici.mp (interior_subset hx)
  have hp : 0 < x := zero_lt_one.trans_le g
  have h := sub_nonneg.mpr g
  dsimp [curvature]
  positivity

theorem reduced_anti : AntitoneOn reduced (Ici 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun _ hx => (reduced_derivative hx).continuousAt.continuousWithinAt)
    (fun _ hx => (reduced_derivative (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have g := mem_Ici.mp (interior_subset hx)
  have hp : 0 < x := zero_lt_one.trans_le g
  have h := sub_nonneg.mpr g
  dsimp [dropRate]
  exact neg_nonpos.mpr (by positivity)

end Kasumi.Drive.Refinement

namespace Kasumi.Drive.Refinement
open Set Metric

def slope (k x : ℝ) := 4*x/3 + k * heatSlope x

variable {x y k : ℝ}

theorem slope_pos (hk : 0 ≤ k) (hx : 1 ≤ x) : 0 < slope k x :=
  add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hk (heat_slope_bounds hx).1)

theorem increasing (hk : 0 ≤ k) (hx : 1 ≤ x) (hxy : x ≤ y) :
    slope k x ≤ slope k y :=
  add_le_add (by linarith) (mul_le_mul_of_nonneg_left (slope_mono hx (hx.trans hxy) hxy) hk)

theorem degree_two (hk : 0 ≤ k) (hx : 1 ≤ x) (hxy : x ≤ y) :
    slope k y * (x-1)^2 ≤ slope k x * (y-1)^2 := by
  rw [slope,slope,add_mul,add_mul]
  refine add_le_add ?_ ?_
  · have h : 0 ≤ (y-x)*(x*y-1) :=
      mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hx
        (hx.trans hxy)))
    linarith only [h]
  rw [reduced_eq,reduced_eq]
  have h := reduced_anti hx (hx.trans hxy) hxy
  have a := mul_le_mul_of_nonneg_left h (show 0 ≤ k*(x-1)^2*(y-1)^2 by positivity)
  linarith only [a]

/-- A lower model of the response derivative anchored at the right endpoint. -/
def minorant (k y x : ℝ) :=
  response k x - slope k y * (x-1)^3 / (3*(y-1)^2)

theorem minorant_derivative (hy : 1 < y) (hx : 1 ≤ x) (k : ℝ) :
    HasDerivAt (minorant k y) (slope k x - slope k y * (x-1)^2 / (y-1)^2) x := by
  have h := (response_derivative k hx).sub
    (((((hasDerivAt_id' x).sub_const 1).pow 3).const_mul (slope k y)).div_const (3*(y-1)^2))
  refine h.congr_deriv ?_
  dsimp [slope]
  have hv := sub_pos.mpr hy
  field_simp
  ring

theorem minorant_mono (hk : 0 ≤ k) (hy : 1 < y) : MonotoneOn (minorant k y) (Icc 1 y) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun _ hx => (minorant_derivative hy hx.1 k).continuousAt.continuousWithinAt)
    (fun _ hx => (minorant_derivative hy (interior_subset hx).1 k).hasDerivWithinAt) ?_
  intro x hx
  have i := interior_subset hx
  have hv := sub_pos.mpr hy
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (degree_two hk i.1 i.2))

theorem gap_lower (hk : 0 ≤ k) (hx : 1 < x) (hxy : x ≤ y) :
    slope k y * (x-1) * (y-x) ≤ (response k y-response k x)*(y-1) := by
  have hy := hx.trans_le hxy
  have h := minorant_mono hk hy (show x ∈ Icc 1 y from ⟨hx.le,hxy⟩) ⟨hy.le,le_rfl⟩ hxy
  have hv := sub_pos.mpr hy
  rw [minorant,minorant] at h
  have d : 0 < 3*(y-1)^2 := by positivity
  have g : slope k y*(y-1)^3/(3*(y-1)^2) - slope k y*(x-1)^3/(3*(y-1)^2) ≤
      response k y - response k x := by linarith only [h]
  rw [← sub_div,div_le_iff₀ d] at g
  have e := mul_nonneg (slope_pos hk hy.le).le (pow_nonneg (sub_nonneg.mpr hxy) 3)
  apply le_of_mul_le_mul_right _ hv
  linarith only [g,e]

theorem gap_upper (hk : 0 ≤ k) (hx : 1 < x) (hxy : x ≤ y) :
    response k y-response k x ≤ slope k y*(y-x) := by
  rcases hxy.eq_or_lt with rfl|lt
  · simp
  have hc : ContinuousOn (response k) (Icc x y) :=
    fun z hz => (response_derivative k (hx.le.trans hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope (response k) (slope k) lt hc
    (fun _ h => response_derivative k (hx.le.trans h.1.le))
  rw [← (eq_div_iff (sub_pos.mpr lt).ne').mp eq]
  exact mul_le_mul_of_nonneg_right (increasing hk (hx.le.trans hz.1.le) hz.2.le) (by linarith)

end Kasumi.Drive.Refinement

namespace Kasumi.Drive.Refinement
open Set Metric

def slopeQ (k x : ℚ) :=
  4*x/3 + k * (2*(x^2-1)^2*(3*x^4+13*x^2+2)/(9*x^2*(x^2+2)^2))

def next (k d y : ℚ) := y - (trial k y - d)/slopeQ k y

def roundUp (b z : ℚ) := b * (⌈z/b⌉:ℤ)

theorem rounding {b : ℚ} (hb : 0 < b) (z : ℚ) :
    z ≤ roundUp b z ∧ roundUp b z < z+b := by
  unfold roundUp
  constructor
  · rw [mul_comm,← div_le_iff₀ hb]
    exact Int.le_ceil _
  · have t := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (z/b)) hb
    rwa [mul_add,mul_one,mul_div_cancel₀ _ hb.ne'] at t

variable {x : ℝ} {k d y b : ℚ}

theorem slope_cast (k y : ℚ) : (slopeQ k y:ℝ) = slope k y := by
  simp [slopeQ,slope,heatSlope]

theorem next_cast (k d y : ℚ) : (next k d y:ℝ) =
    (y:ℝ) - (response k y - d)/slope k y := by simp [next,slope_cast,trial_cast]

theorem quadratic (hk : 0 ≤ k) (hx : 1 < x) (hd : response k x = d) (hy : x ≤ y) :
    x ≤ (next k d y:ℝ) ∧ ((next k d y:ℝ)-x)*((y:ℝ)-1) ≤ ((y:ℝ)-x)^2 := by
  rw [next_cast,← hd]
  have hp := Rat.cast_nonneg (K:=ℝ) |>.mpr hk
  have hm := slope_pos hp (hx.le.trans hy)
  constructor
  · rw [le_sub_comm,div_le_iff₀ hm,mul_comm]
    exact gap_upper hp hx hy
  rw [sub_right_comm,sub_mul,sub_le_comm,div_mul_eq_mul_div,le_div_iff₀ hm]
  linarith only [gap_lower hp hx hy]

theorem iterate_bound {s : ℝ} (hk : 0 ≤ k) (hx : 1 < x) (hd : response k x = d)
    (hy : x ≤ y) (h : (y:ℝ)-x ≤ (x-1)*s) :
    (next k d y:ℝ)-x ≤ (x-1)*s^2 := by
  have a := quadratic hk hx hd hy
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
  calc
    _ ≤ ((next k d y:ℝ)-x)*((y:ℝ)-1) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr a.1)
    _ ≤ _ := a.2
    _ ≤ ((x-1)*s)^2 := pow_le_pow_left₀ (sub_nonneg.mpr hy) h 2
    _ = _ := by ring

end Kasumi.Drive.Refinement

end

#print axioms Kasumi.Drive.Refinement.reduced_eq
#print axioms Kasumi.Drive.Refinement.heatSlope_derivative
#print axioms Kasumi.Drive.Refinement.reduced_derivative
#print axioms Kasumi.Drive.Refinement.slope_mono
#print axioms Kasumi.Drive.Refinement.reduced_anti
#print axioms Kasumi.Drive.Refinement.slope_pos
#print axioms Kasumi.Drive.Refinement.increasing
#print axioms Kasumi.Drive.Refinement.degree_two
#print axioms Kasumi.Drive.Refinement.minorant_derivative
#print axioms Kasumi.Drive.Refinement.minorant_mono
#print axioms Kasumi.Drive.Refinement.gap_lower
#print axioms Kasumi.Drive.Refinement.gap_upper
#print axioms Kasumi.Drive.Refinement.rounding
#print axioms Kasumi.Drive.Refinement.slope_cast
#print axioms Kasumi.Drive.Refinement.next_cast
#print axioms Kasumi.Drive.Refinement.quadratic
#print axioms Kasumi.Drive.Refinement.iterate_bound
