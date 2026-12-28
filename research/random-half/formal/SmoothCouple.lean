import SmoothWeighted

/-! Real-variable estimates for commuting permutations. Four consecutive
subwindows provide a gain in the direction transverse to a derivative.
An orbitwise sum-of-squares certificate avoids spectral assumptions. -/
noncomputable section
namespace Kasumi.Smooth
open Finset
variable {I : Type}

def jump (P : Equiv.Perm I) (s : ℕ) (f : I → ℝ) (i : I) : ℝ :=
  f i - f ((P : I → I)^[s] i)

def avg (P : Equiv.Perm I) (s : ℕ) (f : I → ℝ) (i : I) : ℝ :=
  (f i + f ((P : I → I)^[s] i))/2

def block (P Q : Equiv.Perm I) (s : ℕ) (f : I → ℝ) : I → ℝ :=
  box P s (box Q s f)

theorem block_comm (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I)) (s : ℕ) (f : I → ℝ) :
    block P Q s f = block Q P s f := box_comm P Q hPQ s s f

theorem box_jump (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I)) (s t : ℕ) (f : I → ℝ) :
    box P s (jump Q t f) = jump Q t (box P s f) := by
  ext i
  unfold jump box
  rw [sum_sub_distrib,sub_div]
  have he (j : ℕ) := (hPQ.iterate_iterate j t) i
  simp_rw [he]

theorem tent_delta (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I)) (s : ℕ) (f : I → ℝ) :
    tent P Q s (delta P f) = delta P (tent P Q s f) := by
  change tent P Q s (jump P 1 f) = jump P 1 (tent P Q s f)
  unfold tent
  rw [box_jump Q P hPQ.symm,box_jump Q P hPQ.symm,box_jump P P (Function.Commute.refl _),
    box_jump P P (Function.Commute.refl _)]

theorem box_avg (P : Equiv.Perm I) {s : ℕ} (hs : 0 < s) (f : I → ℝ) :
    box P (2*s) f = avg P s (box P s f) := by
  ext i
  exact (eq_div_iff_mul_eq (by norm_num : (2:ℝ) ≠ 0)).mpr
    ((mul_comm ..).trans (box_twice P hs f i))

theorem avg_box (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I)) (s t : ℕ) (f : I → ℝ) :
    avg P s (box Q t f) = box Q t (avg P s f) := by
  ext i
  unfold avg box
  rw [← add_div,← sum_div,← sum_add_distrib,div_right_comm]
  have he (j : ℕ) := (hPQ.iterate_iterate s j) i
  simp_rw [he]

theorem block_avg (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I)) {s : ℕ} (hs : 0 < s) (f : I → ℝ) :
    block P Q (2*s) f = avg P s (avg Q s (block P Q s f)) := by
  unfold block
  rw [box_avg Q hs,box_avg P hs,avg_box Q P hPQ.symm]

theorem jump_avg (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I)) (s : ℕ) (f : I → ℝ) :
    jump P s (avg Q s f) = avg Q s (jump P s f) := by
  ext i
  unfold avg jump
  rw [hPQ.iterate_iterate s s i]
  ring

variable [Fintype I]

theorem energy_jump (P : Equiv.Perm I) (s : ℕ) (f : I → ℝ) :
    energy (jump P s f) = 4 * (energy f - energy (avg P s f)) := by
  have he (i : I) : (jump P s f i)^2 =
      2 * (f i)^2 + 2 * (f ((P : I → I)^[s] i))^2 - 4 * (avg P s f i)^2 := by
    unfold jump avg
    ring
  unfold energy
  simp_rw [he]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_shift P s (fun i => (f i)^2)]
  ring

/-- The two smallest windows require fewer queries per unit of s². -/
def taper (j : ℕ) : ℝ :=
  if j = 0 then 1/2 else if j = 1 then 9/16 else 1

theorem taper_bounds (j : ℕ) : 0 ≤ taper j ∧ taper j ≤ 1 := by
  unfold taper
  split_ifs <;> norm_num

private def potential (x y z u : ℝ) : ℝ :=
  288*x^2 + 216*y^2 + 72*z^2 - 36*(x*y+y*z+z*u) + 36*x*z - 108*y*u - 36*x*u

/-- The potential difference vanishes upon summation over an orbit.
The remaining two terms form a positivity certificate. -/
private theorem five_point (x y z u v : ℝ) :
    16 * ((x+y+z+u)/4)^2 ≤ 9 * (x^2 + ((x+v)/2)^2) -
      (potential x y z u - potential y z u v)/36 := by
  unfold potential
  linarith only [sq_nonneg (9*x-2*y-6*z-2*u+9*v),sq_nonneg (2*y-3*z+2*u)]

theorem four_point (P : Equiv.Perm I) (s : ℕ) (f : I → ℝ) :
    16 * energy (avg P (2*s) (avg P s f)) ≤
      9 * (energy f + energy (avg P (4*s) f)) := by
  let T := (P : I → I)^[s]
  let W (i : I) := potential (f i) (f (T i)) (f (T (T i))) (f (T (T (T i))))
  have h2 (i : I) : (P : I → I)^[2*s] i = T (T i) := by
    rw [two_mul s,Function.iterate_add_apply]
  have h4 (i : I) : (P : I → I)^[4*s] i = T (T (T (T i))) := by
    rw [show 4*s = 2*s+2*s by omega,Function.iterate_add_apply,h2,h2]
  have h (i : I) : 16 * (avg P (2*s) (avg P s f) i)^2 ≤
      9 * ((f i)^2 + (avg P (4*s) f i)^2) - (W i-W (T i))/36 := by
    have he : avg P (2*s) (avg P s f) i =
        (f i + f (T i) + f (T (T i)) + f (T (T (T i))))/4 := by
      unfold avg
      rw [h2]
      unfold T
      ring
    rw [he,avg,h4]
    exact five_point _ _ _ _ _
  have ht := sum_le_sum (s := univ) fun i _ => h i
  rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_add_distrib,← sum_div,sum_sub_distrib,
    show (∑ i, W (T i)) = ∑ i, W i from sum_shift P s W,sub_self,zero_div,sub_zero] at ht
  exact ht

theorem transverse_quarters (P : Equiv.Perm I) {s : ℕ} (hs : 0 < s) (f : I → ℝ) :
    16 * energy (box P (4*s) f) ≤ 9 * (energy f + energy (avg P (4*s) f)) := by
  have he : box P (4*s) f = box P s (avg P (2*s) (avg P s f)) := by
    rw [show 4*s = 2*(2*s) by omega,box_avg P (show 0 < 2*s by positivity),box_avg P hs,
      avg_box P P (Function.Commute.refl _) s,avg_box P P (Function.Commute.refl _)]
  rw [he]
  exact (mul_le_mul_of_nonneg_left (energy_box P hs _) (by norm_num : (0:ℝ) ≤ 16)).trans
    (four_point P s f)

theorem transverse (P : Equiv.Perm I) (j : ℕ) (f : I → ℝ) :
    16 * taper j * energy (box P (2^j) f) ≤
      9 * (energy f + energy (avg P (2^j) f)) := by
  by_cases h : j < 2
  · have hw : 16 * taper j ≤ 9 := by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> norm_num [taper]
    exact (mul_le_mul_of_nonneg_right hw (energy_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((energy_box P (by positivity) _).trans
        (le_add_of_nonneg_right (energy_nonneg _))) (by norm_num))
  · have ht : taper j = 1 := by
      unfold taper
      split_ifs <;> first | omega | rfl
    rw [ht,mul_one,show (2:ℕ)^j = 4 * 2^(j-2) by
      rw [← show (2:ℕ)^2 = 4 by decide,← pow_add,show 2+(j-2) = j by omega]]
    exact transverse_quarters P (by positivity) f

theorem oriented_energy (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I))
    {s : ℕ} (hs : 0 < s) (f : I → ℝ) :
    (s:ℝ)^2 * energy (delta P (tent P Q s f)) =
      energy (box Q s (jump P s (block P Q s f))) := by
  rw [tent,← box_delta P s,← box_delta P s,energy_drop P hs,box_avg P hs,
    ← energy_jump,box_jump Q P hPQ.symm,block,box_comm Q P hPQ.symm]

theorem directional_bound (P Q : Equiv.Perm I)
    (hPQ : Function.Commute (P : I → I) (Q : I → I))
    (j : ℕ) (f : I → ℝ) :
    taper j * (2:ℝ)^(2*j) * energy (delta P (tent P Q (2^j) f)) ≤
      (9/4) * ((energy (block P Q (2^j) f) - energy (avg P (2^j) (block P Q (2^j) f))) +
      (energy (avg Q (2^j) (block P Q (2^j) f)) - energy (block P Q (2^(j+1)) f))) := by
  have hs : 0 < (2:ℕ)^j := by positivity
  have hp : (2:ℝ)^(2*j) = ((2^j:ℕ):ℝ)^2 := by rw [pow_mul',Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_assoc,hp,oriented_energy P Q hPQ hs,pow_succ' (2:ℕ) j,block_avg P Q hPQ hs]
  have h := transverse Q j (jump P (2^j) (block P Q (2^j) f))
  rw [← jump_avg P Q hPQ,energy_jump,energy_jump] at h
  linarith only [h]

end Kasumi.Smooth
#print axioms Kasumi.Smooth.directional_bound
