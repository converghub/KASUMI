import OpticBits

/-! The exact modulus on the unit interval for a raw pressure perturbation. It is sharp before any lower-moment constraints are used. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
open Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {σ η : ℚ} {o : Ordering}

def drift {K : Type} [Ring K] (k : ℕ) (δ : K) := 1-(1-δ)^k

theorem drift_nonneg (k : ℕ) (hd : 0≤d) (hu : d≤1) : 0≤drift k d :=
  sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hu) (sub_le_self _ hd))

theorem grows (hk : i≤j) (hd : 0≤d) (hu : d≤1) : drift i d≤drift j d :=
  sub_le_sub_left (pow_le_pow_of_le_one (sub_nonneg.mpr hu) (sub_le_self _ hd) hk) 1

theorem worse (k : ℕ) (h : d≤e) (hu : e≤1) : drift k d≤drift k e :=
  sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hu) (sub_le_sub_left h _) _) _

theorem at_most (k : ℕ) (hd : 0≤d) (hu : d≤1) : drift k d≤k*d := by
  induction k with
  | zero => simp [drift]
  | succ k ih =>
    have hm := mul_le_of_le_one_left (drift_nonneg k hd hu) (sub_le_self 1 hd)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (show drift (k+1) d=(1-d)*drift k d+d by unfold drift;rw [pow_succ];ring).trans_le
      (add_le_add_right (hm.trans ih) d)

theorem one_side (k : ℕ) (hy : 0≤y) (hyx : y≤x) (hx : x≤1) : x^k-y^k≤drift k (x-y) := by
  have h₀ := sub_nonneg.mpr hyx
  have h₁ := (sub_le_self x hy).trans hx
  induction k with
  | zero => simp [drift]
  | succ k ih =>
    have ha := mul_le_mul_of_nonneg_left (pow_le_one₀ (hy.trans hyx) hx (n:=k)) h₀
    have hb := (mul_le_mul_of_nonneg_left ih hy).trans (mul_le_mul_of_nonneg_right
      (show y≤1-(x-y) by linarith) (drift_nonneg k h₀ h₁))
    unfold drift at hb ⊢
    rw [pow_succ,pow_succ,pow_succ]
    linarith only [ha,hb]

theorem raw_bound (k : ℕ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (he : |x-y|≤d) (hu : d≤1) : |x^k-y^k|≤drift k d := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy.1 h k))]
    exact (one_side k hy.1 h hx.2).trans (worse k ((le_abs_self _).trans he) hu)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx.1 h k))]
  rw [abs_sub_comm] at he
  exact (one_side k hx.1 h hy.2).trans (worse k ((le_abs_self _).trans he) hu)

theorem sharp (k : ℕ) (hd : 0≤d) (hu : d≤1) :
    ∃ x∈Icc (0:ℝ) 1, ∃ y∈Icc (0:ℝ) 1, |x-y|=d ∧ |x^k-y^k|=drift k d := by
  refine ⟨1,⟨zero_le_one,le_rfl⟩,1-d,⟨sub_nonneg.mpr hu,sub_le_self 1 hd⟩,?_,?_⟩
  · rw [sub_sub_cancel,abs_of_nonneg hd]
  rw [one_pow]
  exact abs_of_nonneg (drift_nonneg k hd hu)

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.drift_nonneg
#print axioms Kasumi.Buried.Moment.Higher.Optic.grows
#print axioms Kasumi.Buried.Moment.Higher.Optic.worse
#print axioms Kasumi.Buried.Moment.Higher.Optic.at_most
#print axioms Kasumi.Buried.Moment.Higher.Optic.one_side
#print axioms Kasumi.Buried.Moment.Higher.Optic.raw_bound
#print axioms Kasumi.Buried.Moment.Higher.Optic.sharp
