import SimplexPositive

/-! Exactness of the normalized volume quadratures after the same
collapsed coordinate change, for all polynomial integrands in range. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

structure Volume (I : Type) [Fintype I] (n : ℕ) where
  Q : Scalar I →ₗ[ℝ] ℝ
  moments : ∀ a, total a ≤ n → Q (mon a) = moment (Fintype.card I) a

variable {n : ℕ} {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

theorem volume_exact (R : Volume I n) {p : Scalar I} (hp : Poly n p) : R.Q p = avg p := by
  induction hp with
  | term a h => rw [avg_monomial,R.moments _ h]
  | @add p q h₁ h₂ ih₁ ih₂ =>
    rw [avg_add h₁ h₂]
    change R.Q (p+q) = _
    rw [map_add,ih₁,ih₂]
  | @scale c p hp ih =>
    rw [avg_scale hp]
    change R.Q (c • p) = _
    rw [map_smul,smul_eq_mul,ih]

def areaVolumeQ (R : Segment α 2 n) (S : Segment β 1 n) :
    Scalar Plane →ₗ[ℝ] ℝ where
  toFun p := ∑ i, ∑ j, R.w i * S.w j * p ![R.t i,(1-R.t i)*S.t j]
  map_add' p q := by simp [mul_add,sum_add_distrib]
  map_smul' c p := by simp [mul_left_comm _ c,mul_sum]

theorem area_volume_moment (R : Segment α 2 n) (S : Segment β 1 n)
    (a : Power Plane) (ha : total a ≤ n) :
    areaVolumeQ R S (mon a) = moment (Fintype.card Plane) a := by
  rw [line_total] at ha
  simpa [areaVolumeQ,Plane,mon,Fin.prod_univ_two,moment,numerator,total,fact_one,
    add_assoc,mul_assoc] using area_powers R S (a 0) (a 1) 0 (by omega)

def areaVolume (R : Segment α 2 n) (S : Segment β 1 n) : Volume Plane n :=
  ⟨areaVolumeQ R S,area_volume_moment R S⟩

def spaceVolumeQ (H : Segment α 3 n) (R : Segment β 2 n) (S : Segment γ 1 n) :
    Scalar Space →ₗ[ℝ] ℝ where
  toFun p := ∑ i, ∑ j, ∑ k, H.w i * R.w j * S.w k *
    p ![H.t i,(1-H.t i)*R.t j,(1-H.t i)*(1-R.t j)*S.t k]
  map_add' p q := by simp [mul_add,sum_add_distrib]
  map_smul' c p := by simp [mul_left_comm _ c,mul_sum]

theorem beta_three (a b c : ℕ) :
    betaMoment 3 a (b+c) * (betaMoment 2 b c * betaMoment 1 c 0) =
      fact 3 * fact a * fact b * fact c / fact (3+a+b+c) := by
  have ht := beta_two b c 0
  simp only [add_zero,fact_one,mul_one] at ht
  rw [ht,betaMoment]
  rw [show 3-1+(b+c) = 2+b+c by omega,show 3+a+(b+c) = 3+a+b+c by omega]
  have hf : fact 3 = 3*fact 2 := by norm_num [fact,Nat.factorial]
  rw [hf]
  push_cast
  field_simp [fact_nonzero]
  ring

theorem space_powers (H : Segment α 3 n) (R : Segment β 2 n) (S : Segment γ 1 n)
    (a b c : ℕ) (ha : a+b+c ≤ n) :
    (∑ i, ∑ j, ∑ k, H.w i * R.w j * S.w k *
      (H.t i ^ a * ((1-H.t i)*R.t j) ^ b * ((1-H.t i)*(1-R.t j)*S.t k) ^ c)) =
      fact 3 * fact a * fact b * fact c / fact (3+a+b+c) := by
  rw [← beta_three,← segment_powers (a := a) (b := b+c) H (by decide) (by omega),
    ← segment_powers (a := b) (b := c) R (by decide) (by omega),
    ← S.moments c (by omega),sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_pow,pow_add]
  ring

theorem space_volume_moment (H : Segment α 3 n) (R : Segment β 2 n) (S : Segment γ 1 n)
    (a : Power Space) (ha : total a ≤ n) :
    spaceVolumeQ H R S (mon a) = moment (Fintype.card Space) a := by
  rw [area_total] at ha
  simpa [spaceVolumeQ,Space,mon,Fin.prod_univ_three,moment,numerator,total,fact_one,
    add_assoc,mul_assoc] using space_powers H R S _ _ _ ha

def spaceVolume (H : Segment α 3 n) (R : Segment β 2 n) (S : Segment γ 1 n) :
    Volume Space n := ⟨spaceVolumeQ H R S,space_volume_moment H R S⟩

def planeVolume3 := areaVolume collapsed3 uniform3
def spaceVolume3 := spaceVolume height3 collapsed3 uniform3

def restrictRule {m : ℕ} (R : Rule I n) (hm : m ≤ n) : Rule I m :=
  ⟨R.Q,R.localize,fun f a ha => R.moments f a (ha.trans hm)⟩

omit [DecidableEq I] in
theorem same_rule {m k : ℕ} (R : Rule I m) (S : Rule I k) (f : Side I)
    (hr : n ≤ m) (hs : n ≤ k) {p : Scalar I} (hp : Poly n p) : R.Q f p = S.Q f p := by
  induction hp with
  | term a h => rw [R.moments _ _ (h.trans hr),S.moments _ _ (h.trans hs)]
  | @add p q _ _ ih₁ ih₂ =>
    change R.Q f (p+q) = S.Q f (p+q)
    rw [map_add,map_add,ih₁,ih₂]
  | @scale c p _ ih =>
    change R.Q f (c • p) = S.Q f (c • p)
    rw [map_smul,map_smul,ih]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.volume_exact
#print axioms Kasumi.Simplex.area_volume_moment
#print axioms Kasumi.Simplex.beta_three
#print axioms Kasumi.Simplex.space_powers
#print axioms Kasumi.Simplex.space_volume_moment
#print axioms Kasumi.Simplex.same_rule
