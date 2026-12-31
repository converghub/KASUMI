import wave_bound

/-! Refined jump estimates. A side difference is tracked at a common strength x.
Thus all terms independent of the cell cancel, even if their magnitude is large. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

structure Delta {V : Type*} [NormedAddCommGroup V] (x y : V) (d : ℚ) : Prop where
  bound : ‖x-y‖ ≤ (d : ℝ)

namespace Delta

variable {V T : Type*} [NormedAddCommGroup V] [NormedAddCommGroup T]
  {x y : V} {u v : T} {a b d e : ℚ}

theorem nonneg (h : Delta x y d) : 0 ≤ (d : ℝ) := (norm_nonneg _).trans h.bound

theorem constant (x : V) : Delta x x 0 := ⟨by simp⟩

theorem same (h : Delta x y d) (u : T) : Delta u u d :=
  ⟨by simpa using h.nonneg⟩

theorem widen (h : Delta x y d) (hle : (d : ℝ) ≤ (e : ℝ)) :
    Delta x y e := ⟨h.bound.trans hle⟩

theorem maxL (h : Delta x y d) (e : ℚ) : Delta x y (max d e) :=
  h.widen (Rat.cast_le.mpr (le_max_left _ _))

theorem maxR (h : Delta x y d) (e : ℚ) : Delta x y (max e d) :=
  h.widen (Rat.cast_le.mpr (le_max_right _ _))

theorem symm (h : Delta x y d) : Delta y x d := ⟨(norm_sub_rev _ _).trans_le h.bound⟩

theorem congr {r s : V} (h : Delta x y d) (he : x-y = r-s) : Delta r s d :=
  ⟨by rw [← he]; exact h.bound⟩

theorem neg (h : Delta x y d) : Delta (-x) (-y) d := by
  constructor
  rw [← neg_sub',norm_neg]
  exact h.bound

theorem whenTrue (h : Delta x y d) (c : Prop) [Decidable c] :
    Delta (if c then x else 0) (if c then y else 0) d := by
  by_cases hc : c
  · simpa only [if_pos hc] using h
  · simpa only [if_neg hc] using h.same (0:V)

theorem branch (c : Prop) [Decidable c] {r s : V} (h : Delta x y d) (g : Delta r s d) :
    Delta (if c then x else r) (if c then y else s) d := by
  by_cases hc : c
  · simpa only [if_pos hc] using h
  · simpa only [if_neg hc] using g

theorem add {r s : V} (h : Delta x y d) (g : Delta r s e) : Delta (x+r) (y+s) (d+e) := by
  constructor
  rw [add_sub_add_comm,Rat.cast_add]
  exact (norm_add_le _ _).trans (add_le_add h.bound g.bound)

theorem sub {r s : V} (h : Delta x y d) (g : Delta r s e) : Delta (x-r) (y-s) (d+e) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem prod (h : Delta x y d) (g : Delta u v e) : Delta (x,u) (y,v) (max d e) :=
  ⟨norm_prod_le_iff.mpr ⟨(h.maxL e).bound,(g.maxR d).bound⟩⟩

theorem pi {I : Type*} [Fintype I] [Nonempty I] {f g : I → V}
    (h : ∀ i, Delta (f i) (g i) d) : Delta f g d := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨(pi_norm_le_iff_of_nonneg (h i).nonneg).mpr (fun j => (h j).bound)⟩

variable {r s t z : ℝ}

theorem of_abs (h : |r - s| ≤ (d : ℝ)) : Delta r s d :=
  ⟨(Real.norm_eq_abs _).trans_le h⟩

theorem abs_bound (h : Delta r s d) : |r - s| ≤ (d : ℝ) :=
  (Real.norm_eq_abs _).symm.trans_le h.bound

theorem factor (h : Delta r s d) (hz : ‖z‖ ≤ (e : ℝ)) :
    Delta (r*z) (s*z) (d*e) := by
  constructor
  rw [← sub_mul,norm_mul,Rat.cast_mul]
  exact mul_le_mul h.bound hz (norm_nonneg _) h.nonneg

theorem scale (h : Delta r s d) (hz : ‖z‖ ≤ (e : ℝ)) :
    Delta (z*r) (z*s) (e*d) := by
  constructor
  rw [← mul_sub,norm_mul,Rat.cast_mul]
  exact mul_le_mul hz h.bound (norm_nonneg _) ((norm_nonneg _).trans hz)

theorem mul (h : Delta r s d) (g : Delta t z e)
    (hs : ‖s‖ ≤ (a : ℝ)) (ht : ‖t‖ ≤ (b : ℝ)) : Delta (r*t) (s*z) (d*b+a*e) := by
  constructor
  rw [show r*t-s*z=(r*t-s*t)+(s*t-s*z) by ring,Rat.cast_add]
  exact (norm_add_le _ _).trans (add_le_add (h.factor ht).bound (g.scale hs).bound)

theorem logarithm (h : Delta r s d) (hr : 1/2 ≤ r) (hs : 1/2 ≤ s) :
    Delta (Real.log r) (Real.log s) (2*d) := by
  apply of_abs
  rw [Rat.cast_mul,Rat.cast_ofNat]
  exact (log_diff hr hs).trans (mul_le_mul_of_nonneg_left h.abs_bound (by norm_num))

end Delta

end Kasumi.Drive.Bound

/-! Side differences of the gas scales. D bounds the excess x−1 at the common
strength. The entropy coordinate retains its cubic order in this excess. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

namespace Spread

def ratio (D : ℚ) := min (4/3*D) 2

def normal (R D : ℚ) := min (4/3*D) (2/3*R)

def caloric (R D : ℚ) := (R+1)/3*D

def pressure (R D : ℚ) := 2*(R+1)/3*D

def entropic (R D : ℚ) := min (16/27*D^3) (2/27*(R+1)*D)

structure Excess (R D : ℚ) (q : Shock.Strength) : Prop where
  cap : q.Q ≤ R
  excess : q.Q-1 ≤ D

namespace Excess

variable {R D : ℚ} {q : Shock.Strength}

theorem of_point {x : ℝ} (hx : x ∈ strengths R) (hd : x-1 ≤ (D : ℝ)) :
    Excess R D (wave x) :=
  ⟨(wave_Q hx.1).trans_le hx.2,by rw [wave_Q hx.1]; exact hd⟩

theorem square_bound (h : Excess R D q) : q.Q^2-1 ≤ ((R+1)*D : ℚ) := by
  rw [Rat.cast_mul,Rat.cast_add,Rat.cast_one]
  calc
    q.Q^2-1 = (q.Q+1)*(q.Q-1) := by ring
    _ ≤ _ := mul_le_mul (add_le_add_right h.cap _) h.excess (sub_nonneg.mpr q.supersonic.le)
      (by linarith [q.supersonic,h.cap])

theorem ratio_gap (h : Excess R D q) : Delta q.R 1 (ratio D) := by
  have hp := q.supersonic
  apply Delta.of_abs
  rw [abs_of_pos (sub_pos.mpr q.compressive),ratio,Rat.cast_min]
  refine le_min ?_ (by norm_num; linarith [q.R_lt])
  have hm : 2*(q.Q+1)/(q.Q^2+2) ≤ 4/3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc
    q.R-1 = 2*(q.Q+1)/(q.Q^2+2)*(q.Q-1) := by
      unfold Shock.Strength.R
      field_simp
      ring
    _ ≤ _ := by
      push_cast
      exact mul_le_mul hm h.excess (sub_nonneg.mpr hp.le) (by norm_num)

theorem normal_gap (h : Excess R D q) : Delta (q.Q/q.R) q.Q (normal R D) := by
  have hp := q.supersonic
  have hi := inv_le_one_of_one_le₀ hp.le
  have hi' := inv_pos.mpr q.Q_pos
  have hl : q.Q-q.Q⁻¹ ≤ 2*(q.Q-1) := by
    have he := mul_inv_cancel₀ q.Q_pos.ne'
    nlinarith only [he,mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hi)]
  apply Delta.of_abs
  rw [Gas.speed_identity,abs_sub_comm,abs_of_nonneg (by linarith),normal,Rat.cast_min]
  push_cast
  exact le_min (by linarith [h.excess]) (by linarith [h.cap])

theorem pressure_gap (h : Excess R D q) : Delta (q.R*q.down) (1*q.up) (pressure R D) := by
  have hp := q.supersonic
  apply Delta.of_abs
  rw [pressure_of_strength,q.up_eq,Drive.pressure,abs_of_nonneg (by nlinarith),pressure]
  have hs := h.square_bound
  push_cast at hs ⊢
  nlinarith

theorem energy_gap (h : Excess R D q) : Delta q.down q.up (caloric R D) := by
  have hp := q.supersonic
  have he : q.down-q.up = (q.Q^2-1)*((4+2/q.Q^2)/18) := by
    rw [Gas.down_identity,q.up_eq]
    have hn := q.Q_pos.ne'
    field_simp
    ring
  have hb : (4+2/q.Q^2)/18 ≤ 1/3 := by
    have ht := div_le_self (by norm_num : (0:ℝ) ≤ 2) (show 1 ≤ q.Q^2 by nlinarith)
    linarith
  have hn : 0 ≤ q.Q^2-1 := by nlinarith
  apply Delta.of_abs
  rw [he,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hb hn).trans
    ((mul_le_mul_of_nonneg_right h.square_bound (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq
      (by simp [caloric]; ring))

theorem entropy_gap (h : Excess R D q) :
    Delta (q.down/q.R) (q.up/1) (entropic R D) := by
  have hp := q.supersonic
  have hn := q.Q_pos
  have he : q.down/q.R-q.up = (2/27)*(q.Q^2-1)^3/q.Q^4 := by
    rw [Gas.entropy_identity,q.up_eq]
    field_simp
    ring
  have hs : 0 ≤ q.Q^2-1 := by nlinarith
  have hv : 0 ≤ (D : ℝ) := (sub_nonneg.mpr hp.le).trans h.excess
  apply Delta.of_abs
  rw [div_one,he,abs_of_nonneg (by positivity),entropic,Rat.cast_min]
  refine le_min ?_ ?_
  · have ht : q.Q^2-1 ≤ 2*q.Q*D := by
      nlinarith [mul_le_mul_of_nonneg_left h.excess hn.le]
    have hb := pow_le_pow_left₀ hs ht 3
    rw [div_le_iff₀ (by positivity)]
    push_cast
    calc
      _ ≤ (2:ℝ)/27*(2*q.Q*D)^3 := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = (16:ℝ)/27*(D:ℝ)^3*q.Q^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hp.le (by decide : 3 ≤ 4)) (by positivity)
  · have ht : (q.Q^2-1)^2 ≤ q.Q^4 :=
      (pow_le_pow_left₀ hs (sub_le_self _ zero_le_one) 2).trans_eq (by ring)
    rw [div_le_iff₀ (by positivity)]
    have he' := mul_le_mul h.square_bound ht (sq_nonneg _)
      (hs.trans h.square_bound)
    have hm := mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 2/27)
    push_cast at hm ⊢
    nlinarith only [hm]

end Excess
end Spread

end Kasumi.Drive.Bound

#print axioms Kasumi.Drive.Bound.Delta.nonneg
#print axioms Kasumi.Drive.Bound.Delta.constant
#print axioms Kasumi.Drive.Bound.Delta.same
#print axioms Kasumi.Drive.Bound.Delta.widen
#print axioms Kasumi.Drive.Bound.Delta.maxL
#print axioms Kasumi.Drive.Bound.Delta.maxR
#print axioms Kasumi.Drive.Bound.Delta.symm
#print axioms Kasumi.Drive.Bound.Delta.congr
#print axioms Kasumi.Drive.Bound.Delta.neg
#print axioms Kasumi.Drive.Bound.Delta.whenTrue
#print axioms Kasumi.Drive.Bound.Delta.branch
#print axioms Kasumi.Drive.Bound.Delta.add
#print axioms Kasumi.Drive.Bound.Delta.sub
#print axioms Kasumi.Drive.Bound.Delta.prod
#print axioms Kasumi.Drive.Bound.Delta.pi
#print axioms Kasumi.Drive.Bound.Delta.of_abs
#print axioms Kasumi.Drive.Bound.Delta.abs_bound
#print axioms Kasumi.Drive.Bound.Delta.factor
#print axioms Kasumi.Drive.Bound.Delta.scale
#print axioms Kasumi.Drive.Bound.Delta.mul
#print axioms Kasumi.Drive.Bound.Delta.logarithm
#print axioms Kasumi.Drive.Bound.Spread.Excess.of_point
#print axioms Kasumi.Drive.Bound.Spread.Excess.square_bound
#print axioms Kasumi.Drive.Bound.Spread.Excess.ratio_gap
#print axioms Kasumi.Drive.Bound.Spread.Excess.normal_gap
#print axioms Kasumi.Drive.Bound.Spread.Excess.pressure_gap
#print axioms Kasumi.Drive.Bound.Spread.Excess.energy_gap
#print axioms Kasumi.Drive.Bound.Spread.Excess.entropy_gap
