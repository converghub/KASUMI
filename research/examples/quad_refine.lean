import quad_start
import quad_newton
import quad_numeric

/-! Round relative to the sonic endpoint and double the certified bit count. -/
noncomputable section

namespace Kasumi.Drive.Refinement
open Set Metric

open Quadrature.Numeric

def fraction (i : ℕ) := (1:ℚ) / 2^(2^i)
def mesh (v : ℚ) (i : ℕ) := v * fraction i / 16

/-- A rational upper iterate. The ceiling is relative to the sonic value. -/
def raise (k d v y : ℚ) (i : ℕ) :=
  1 + roundUp (mesh v (i+1)) (next k d y - 1)

def track (k d : ℚ) : ℕ → ℚ
  | 0 => (bracket k d 4).2
  | i+1 => raise k d (cap k d) (track k d i) i

theorem fraction_pos (i : ℕ) : 0 < fraction i := by unfold fraction; positivity

theorem fraction_succ (i : ℕ) : fraction (i+1) = (fraction i)^2 := by
  rw [fraction,fraction,pow_succ,pow_mul,div_pow,one_pow]

variable {k d v y : ℚ}

theorem raise_bounds (k d y : ℚ) (hv : 0 < v) (i : ℕ) :
    next k d y ≤ raise k d v y i ∧ raise k d v y i < next k d y + mesh v (i+1) := by
  have h := fraction_pos (i+1)
  have a := rounding (by unfold mesh; positivity : 0 < mesh v (i+1)) (next k d y-1)
  unfold raise
  constructor <;> linarith

theorem track_bounds (hk : 0 ≤ k) (hd : 1/2 < d) (i : ℕ) :
    recover k d ≤ (track k d i:ℝ) ∧
    (track k d i:ℝ) - recover k d ≤ (recover k d - 1)*fraction i/2 := by
  induction i with
  | zero =>
    rw [track,show fraction 0 = 1/2 by norm_num [fraction]]
    push_cast
    exact ⟨(warmup hk hd).1,by linarith only [(warmup hk hd).2]⟩
  | succ i h =>
    rw [track]
    have hr := root_spec hk hd
    have hn := (quadratic hk hr.1 hr.2 h.1).1
    have r := raise_bounds k d (track k d i) (cap_pos k hd) i
    refine ⟨hn.trans (Rat.cast_le.mpr r.1),?_⟩
    have f := iterate_bound (s:=(fraction i:ℝ)/2) hk hr.1 hr.2 h.1 (by
      rw [← mul_div_assoc]
      exact h.2)
    have w := Rat.cast_lt (K:=ℝ) |>.mpr r.2
    have g := mul_le_mul_of_nonneg_right (cap_bounds hk hd).1 (sq_nonneg (fraction i:ℝ))
    rw [Rat.cast_add,mesh,fraction_succ] at w
    rw [fraction_succ]
    push_cast at w ⊢
    linarith only [f,g,w]

def count (v τ : ℚ) := halves (strictBitCount v (2*τ))

def value (k d τ : ℚ) := track k d (count (cap k d) τ)

theorem count_iff (hv : 0 < v) {τ : ℚ} (ht : 0 < τ) (i : ℕ) :
    count v τ ≤ i ↔ v*fraction i/2 < τ := by
  rw [count,halves_iff,strictBitCount_iff hv.le (by positivity),
    fraction,← mul_div_assoc,mul_one]
  conv_rhs => rw [div_lt_iff₀ (by norm_num),mul_comm τ]

theorem value_spec (hk : 0 ≤ k) (hd : 1/2 < d) {τ : ℚ} (ht : 0 < τ) :
    recover k d ≤ (value k d τ:ℝ) ∧ (value k d τ:ℝ) - recover k d < τ := by
  let m := count (cap k d) τ
  have a := track_bounds hk hd m
  have e := (count_iff (cap_pos k hd) ht m).mp le_rfl
  have z := (Rat.cast_lt (K:=ℝ)).mpr e
  push_cast at z
  exact ⟨a.1,a.2.trans_lt (lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cap_bounds hk hd).2
      (Rat.cast_nonneg.mpr (fraction_pos m).le)) (by norm_num)) z)⟩

end Kasumi.Drive.Refinement

namespace Kasumi.Drive.Refinement
open Set Metric

def upper (k d : ℚ) := 1+5*cap k d/4

theorem upper_le (k d : ℚ) (hd : 1/2 < d) : upper k d ≤ 1 + d := by
  unfold upper
  linarith [cap_le k d]

theorem rate_interval {k d r : ℚ} (hk : 0 ≤ k) (hd : 1/2 < d) (hr : 0 < r)
    (hu : r ≤ cap k d/8) :
    let c := value k d r
    1 < c-r ∧ c+r ≤ upper k d ∧ recover k d ≤ (c:ℝ) ∧ |recover k d-c| < (r:ℝ) := by
  intro c
  obtain ⟨h₁,h₂⟩ := cap_bounds hk hd
  obtain ⟨a,b⟩ := value_spec hk hd hr
  have h := (Rat.cast_le (K:=ℝ)).mpr hu
  have g : (0:ℝ) < r := Rat.cast_pos.mpr hr
  have e : (c:ℝ) - recover k d < (r:ℝ) := b
  have f : recover k d ≤ (c:ℝ) := a
  push_cast at h
  refine ⟨?_,?_,f,by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr f)]; exact e⟩
  · apply (Rat.cast_lt (K:=ℝ)).mp
    push_cast
    linarith
  apply (Rat.cast_le (K:=ℝ)).mp
  unfold upper
  push_cast
  linarith

end Kasumi.Drive.Refinement

end

#print axioms Kasumi.Drive.Refinement.fraction_pos
#print axioms Kasumi.Drive.Refinement.fraction_succ
#print axioms Kasumi.Drive.Refinement.raise_bounds
#print axioms Kasumi.Drive.Refinement.track_bounds
#print axioms Kasumi.Drive.Refinement.count_iff
#print axioms Kasumi.Drive.Refinement.value_spec
#print axioms Kasumi.Drive.Refinement.upper_le
#print axioms Kasumi.Drive.Refinement.rate_interval
